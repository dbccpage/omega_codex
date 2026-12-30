import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.HNNExtension
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.Defs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Th
open _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Sh BlockPoles Function Topology
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Q : Subgroup G} (σ : Representation R Q W) (I C : Subgroup G) (L : Set G)

structure Dec : Prop where
  isOpen : IsOpen (C : Set G)
  le : C ≤ I
  normal : ∀ i ∈ I, ∀ k ∈ C, i⁻¹ * k * i ∈ C
  sub : L ⊆ C
  dec : ∀ i ∈ I, ∃ q ∈ Q, ∃ l ∈ L, i = q * l
  triv : ∀ q : Q, q.1 ∈ C → σ q = 1

def fixedInducedFunctions : Submodule R (fns σ (I.subgroupOf Q)) where
  carrier := {f | ∀ k ∈ C, ∀ g, f.1 (g * k) = f.1 g}
  zero_mem' _ _ _ := rfl
  add_mem' a b k m g := congrArg₂ (· + ·) (a k m g) (b k m g)
  smul_mem' r _ a k m g := congrArg (r • ·) (a k m g)

def fixRep : Representation R G (fixedInducedFunctions σ I C) := (rep σ _).subrepresentation _ fun x f a k m g => by simpa [mul_assoc] using a k m (x⁻¹ * g)

variable {σ I C L} (D : Dec σ I C L) {f : G → W}

theorem Mem.hk_eq {H t} (h : Mem σ H f) (m : t ∈ H) (g) : hk σ H t f g = f g := by
  have e (u) (k : u ∈ H) : ((u * t : Q) : Q ⧸ H) = (1 : Q) := (QuotientGroup.eq.2 (by simpa using mul_mem k m)).symm
  have : {x : Q ⧸ H | ∃ h ∈ H, x = ↑(h * t)} = {((1 : Q) : Q ⧸ H)} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨t, m, (e t m).symm⟩, fun x ⟨u, k, a⟩ => a.trans (e u k)⟩
  rw [hk, this, finsum_mem_singleton, h.loc_mk]; simp

include D

theorem Dec.hecke_mul_right_invariant (h : Mem σ (I.subgroupOf Q) f) {t : Q} (mem : ∀ l ∈ L, t.1⁻¹ * l * t.1 ∈ I) (inv : ∀ l ∈ L, ∀ g, f (g * (t.1⁻¹ * l * t.1)) = f g) {k} (m : k ∈ C) (g) :
    hk σ (I.subgroupOf Q) t f (g * k) = hk σ (I.subgroupOf Q) t f g := by
  obtain ⟨j, e⟩ : ∃ j : Q ⧸ I.subgroupOf Q → G ⧸ I, ∀ q : Q, j q = q.1 :=
    ⟨fun x => x.out.1, fun q => QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (q : Q ⧸ I.subgroupOf Q).out_eq'))⟩
  have inj : ∀ x y, j x = j y → x = y := QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b k => by
    rw [e, e] at k; rw [QuotientGroup.eq] at k ⊢; exact k
  unfold hk
  set X := {x : Q ⧸ I.subgroupOf Q | ∃ h ∈ I.subgroupOf Q, x = ↑(h * t)}
  have : ∀ k ∈ C, ∀ x ∈ X, ∃ y ∈ X, j y = k • j x ∧ loc σ _ f (g * k) x = loc σ _ f g y := by
    rintro k m _ ⟨u, hu, rfl⟩
    have c := D.normal u hu k m
    obtain ⟨q, hq, l, hl, eq⟩ := D.dec _ (D.le c)
    lift q to Q using hq
    rw [eq, mul_mem_cancel_right (show l ∈ C from D.sub hl)] at c
    obtain rfl : k = u * (q * l) * u.1⁻¹ := by rw [← eq]; group
    refine ⟨_, ⟨u * q, mul_mem hu (D.le c), rfl⟩, ?_, ?_⟩
    · simpa [e, QuotientGroup.eq, mul_assoc] using mem l hl
    · rw [h.loc_mk, h.loc_mk, ← inv l hl (g * ↑(u * q * t))]; simp [D.triv q c, mul_assoc]
  choose! y a b c using this
  refine finsum_mem_eq_of_bijOn (y k) (Set.InvOn.bijOn (f' := y k⁻¹) ⟨fun x n => inj _ _ ?_, fun x n => inj _ _ ?_⟩ (a k m) (a _ (inv_mem m))) (c k m)
  · rw [b _ (inv_mem m) _ (a k m x n), b k m x n, inv_smul_smul]
  · rw [b _ m _ (a _ (inv_mem m) x n), b _ (inv_mem m) x n, smul_inv_smul]

theorem Dec.finite (h : Mem σ (I.subgroupOf Q) f) : ∃ s : Finset (G ⧸ I), ∀ g, f g ≠ 0 → ↑g ∈ s := by
  obtain ⟨E, c, s⟩ := h.cpt
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono D.le D.isOpen)
  exact ⟨(c.image (QuotientGroup.continuous_mk (N := I))).finite_of_discrete.toFinset, fun g n =>
    let ⟨q, m, k⟩ := s g n; (Set.Finite.mem_toFinset _).2 ⟨_, k, QuotientGroup.mk_mul_of_mem _ m⟩⟩

variable (cpt : ∃ E, IsCompact E ∧ ∀ i ∈ I, ∃ q : Q, q.1 ∈ I ∧ i * q ∈ E)
include cpt

theorem Dec.mem (eqv : ∀ q : Q, q.1 ∈ I → ∀ g, σ q (f (g * q)) = f g) (inv : ∀ k ∈ C, ∀ g, f (g * k) = f g) (s : Finset (G ⧸ I)) (su : ∀ g, f g ≠ 0 → ↑g ∈ s) :
    Mem σ (I.subgroupOf Q) f := by
  obtain ⟨E, c, h⟩ := cpt
  refine ⟨eqv, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, _, (s.finite_toSet.image Quotient.out).isCompact.mul c, fun g n => ?_⟩
  · rw [← map_mul_left_nhds_one, Filter.eventually_map]; exact Filter.mem_of_superset (D.isOpen.mem_nhds C.one_mem) fun k m => inv k m g
  · obtain ⟨q, m, k⟩ := h _ (QuotientGroup.eq.1 (g : G ⧸ I).out_eq')
    exact ⟨q, m, _, ⟨_, su g n, rfl⟩, _, k, by simp [mul_assoc]⟩

theorem Dec.exists_ret : ∃ π : fns σ (I.subgroupOf Q) →ₗ[R] fixedInducedFunctions σ I C, ∀ m : fixedInducedFunctions σ I C, π m = m := by
  have this (g : G) : ∃ k ∈ C, (g : G ⧸ I).out⁻¹ * g * k ∈ Q := by
    obtain ⟨q, hq, l, hl, e⟩ := D.dec _ (QuotientGroup.eq.1 (g : G ⧸ I).out_eq')
    exact ⟨l⁻¹, inv_mem (D.sub hl), by rwa [e, mul_inv_cancel_right]⟩
  choose κ c hκ using this
  have key {f} (h : Mem σ (I.subgroupOf Q) f) (g : G) {k} (m : k ∈ C) (hq : (g : G ⧸ I).out⁻¹ * g * k ∈ Q) : f (g * κ g) = f (g * k) := by
    have n := mul_mem (inv_mem m) (c g)
    rw [← h.eqv ⟨k⁻¹ * κ g, by simpa [mul_assoc] using mul_mem (inv_mem hq) (hκ g)⟩ (D.le n) (g * k), D.triv _ n]; simp [mul_assoc]
  have inv {f} (h : Mem σ (I.subgroupOf Q) f) (k) (m : k ∈ C) (g) : f (g * k * κ (g * k)) = f (g * κ g) := by
    rw [key h g (mul_mem m (c (g * k))) (by simpa only [mul_assoc, QuotientGroup.mk_mul_of_mem g (D.le m)] using hκ (g * k)), mul_assoc]
  have mem {f} (h : Mem σ (I.subgroupOf Q) f) : Mem σ (I.subgroupOf Q) fun g => f (g * κ g) := by
    obtain ⟨s, su⟩ := D.finite h
    refine D.mem cpt (fun q m g => ?_) (inv h) s fun g n => QuotientGroup.mk_mul_of_mem g (D.le (c g)) ▸ su _ n
    rw [key h (g * q) (D.normal q m _ (c g)) (by rw [QuotientGroup.mk_mul_of_mem g m]; convert mul_mem (hκ g) q.2 using 1; group), ← h.eqv q m (g * κ g)]
    simp [mul_assoc]
  exact ⟨⟨⟨fun f => ⟨⟨_, mem f.2⟩, inv f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun m => Subtype.ext (Subtype.ext (funext fun g => m.2 _ (c g) g))⟩

theorem Dec.exists_cut [IsNoetherian R W] : ∃ P : G ⧸ I → Module.End R (fixedInducedFunctions σ I C), (∀ (g : G) q v, P (g • q) (fixRep σ I C g v) = fixRep σ I C g (P q v)) ∧
    (∀ v, ∑ᶠ q, P q v = v) ∧ (LinearMap.range (P (1 : G))).FG := by
  let E (g : G) : fixedInducedFunctions σ I C →ₗ[R] W := LinearMap.proj g ∘ₗ (fns σ _).subtype ∘ₗ (fixedInducedFunctions σ I C).subtype
  have ext {v w} (h : ∀ g, E g v = E g w) : v = w := Subtype.ext (Subtype.ext (funext h))
  have this (x : G ⧸ I) : ∃ P : Module.End R (fixedInducedFunctions σ I C), ∀ v (g : G), E g (P v) = if ↑g = x then E g v else 0 := by
    have this (v) : ∃ w, ∀ g : G, E g w = if ↑g = x then E g v else 0 := by
      have inv (k) (m : k ∈ C) (g : G) : (if ↑(g * k) = x then v.1.1 (g * k) else 0) = if ↑g = x then v.1.1 g else 0 := by
        rw [QuotientGroup.mk_mul_of_mem g (D.le m), v.2 k m]
      refine ⟨⟨⟨fun g : G => if ↑g = x then v.1.1 g else 0, D.mem cpt (fun q m g => ?_) inv {x} (by simp +contextual)⟩, inv⟩, fun _ => rfl⟩
      rw [QuotientGroup.mk_mul_of_mem g m, apply_ite (σ q), v.1.2.eqv q m, map_zero]
    choose P e using this
    exact ⟨⟨⟨P, fun _ _ => ext fun g => by simp only [e, map_add, ite_add_zero]⟩, fun _ _ => ext fun g => by simp [e]⟩, e⟩
  choose P e using this
  have left (x g v) : E g (fixRep σ I C x v) = E (x⁻¹ * g) v := rfl
  refine ⟨P, fun x q v => ext fun g => by simp [e, left, ← inv_smul_eq_iff], fun v => ?_, ?_⟩
  · obtain ⟨s, su⟩ : ∃ s : Finset (G ⧸ I), ∀ g : G, E g v ≠ 0 → (g : G ⧸ I) ∈ s := D.finite v.1.2
    rw [finsum_eq_sum_of_support_subset (s := s) _ (support_subset_iff'.2 fun x n => ext fun g => ?_)]
    · exact ext fun g => by simpa [e, eq_comm (a := (0 : W))] using not_imp_comm.1 (su g)
    · rw [e, map_zero, ite_eq_right_iff]; rintro rfl; exact not_imp_comm.1 (su g) n
  refine Module.Finite.iff_fg.1 (Module.Finite.of_injective (E 1 ∘ₗ Submodule.subtype _) ?_)
  rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩ k
  have k : v.1.1 1 = w.1.1 1 := show E 1 v = E 1 w by simpa [e] using k
  refine Subtype.ext (ext fun g => ?_)
  simp only [e]; split_ifs with m
  swap; · rfl
  have m : g ∈ I := by simpa using QuotientGroup.eq.1 m
  obtain ⟨q, hq, l, hl, rfl⟩ := D.dec g m
  rw [mul_mem_cancel_right (D.le (D.sub hl))] at m
  rw [← v.1.2.eqv ⟨q, hq⟩ m, ← w.1.2.eqv ⟨q, hq⟩ m, one_mul] at k
  exact (v.2 l (D.sub hl) q).trans (((σ.apply_bijective _).1 k).trans (w.2 l (D.sub hl) q).symm)

variable {τ : Q} (down : ∀ l ∈ L, τ.1⁻¹ * l * τ.1 ∈ L) (small : ∀ V ∈ 𝓝 (1 : G), ∃ n : ℕ, ∀ l ∈ L, ∀ i ∈ I, i⁻¹ * ((τ.1 ^ n)⁻¹ * l * τ.1 ^ n) * i ∈ V)
include down small

omit cpt in
theorem Dec.big (h : Mem σ (I.subgroupOf Q) f) : ∃ n : ℕ, ∀ k ∈ C, ∀ g, hk σ (I.subgroupOf Q) (τ ^ n) f (g * k) = hk σ (I.subgroupOf Q) (τ ^ n) f g := by
  obtain ⟨V, m, k⟩ := h.right
  have dn (n : ℕ) (l) (m : l ∈ L) : (τ.1 ^ n)⁻¹ * l * τ.1 ^ n ∈ L := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [pow_succ, mul_assoc] using down _ ih
  exact (small V m).imp fun n e _ => D.hecke_mul_right_invariant (t := τ ^ n) h (fun l m => D.le (D.sub (dn n l m))) fun l m => k _ fun q => e l m q

omit cpt in
theorem Dec.zero (m : τ ∈ I.subgroupOf Q) : ∃ Φ : fixedInducedFunctions σ I C →ₗ[R] fns σ (I.subgroupOf Q), Bijective Φ ∧ ∀ g a, Φ (fixRep σ I C g a) = rep σ _ g (Φ a) := by
  refine ⟨(fixedInducedFunctions σ I C).subtype, ⟨Subtype.val_injective, fun f => ⟨⟨f, ?_⟩, rfl⟩⟩, fun _ _ => rfl⟩
  obtain ⟨n, k⟩ := D.big down small f.2
  simp only [Mem.hk_eq f.2 (pow_mem m n)] at k; exact k

theorem Dec.first {H} (h : AscendingHNNTelescope (I.subgroupOf Q) H τ) {s} (sec : ArtinAllFields.Cx.Ind.IsSec Q s) (cl : IsClosed (Q : Set G)) (op : IsOpen (I.subgroupOf Q : Set Q))
    (sm : ∀ᶠ q in 𝓝 1, σ q = 1) : ∃ (U : Module.End R (fixedInducedFunctions σ I C)) (Φ : fixedInducedFunctions σ I C →ₗ[R] fns σ H), IsTelescope₂ U Φ ∧
      (∀ g a, U (fixRep σ I C g a) = fixRep σ I C g (U a)) ∧ ∀ g a, Φ (fixRep σ I C g a) = rep σ H g (Φ a) := by
  obtain ⟨U, Φ, T, hU, hΦ, pw⟩ := h.tel sec cl op sm
  obtain ⟨π, ret⟩ := D.exists_ret cpt
  have st (f) (m : f ∈ fixedInducedFunctions σ I C) : U f ∈ fixedInducedFunctions σ I C := fun k n g => by
    rw [← pow_one U, pw, pow_one]; exact D.hecke_mul_right_invariant f.2 (fun l n => D.le (D.sub (down l n))) (fun l n => m _ (D.sub (down l n))) n g
  exact ⟨_, _, T.sub st π ret fun f => (D.big down small f.2).imp fun n k => by rw [← pw] at k; exact k, fun g a => Subtype.ext (hU g a), fun g a => hΦ g a⟩
end

theorem ascendingHNN_induction {G ι : Type} [Group G] [Finite ι] {Q : Subgroup G} {H₀ : Subgroup Q} {τ : Q} {P : Subgroup Q → Prop} (h : ι → Q →* Multiplicative ℤ)
    (ker : ∀ x, ∀ q ∈ H₀, h x q = 1) (big : ∀ q, (∀ x, h x q = 1) → ∃ n : ℕ, τ ^ n * q * (τ ^ n)⁻¹ ∈ H₀) (un : τ ∈ H₀ ∨ ∃ x, IsUnit (h x τ).toAdd)
    (up : ∀ q ∈ H₀, τ * q * τ⁻¹ ∈ H₀) (zero : τ ∈ H₀ → P H₀) (first : ∀ H, AscendingHNNTelescope H₀ H τ → P H) (next : ∀ H H' t, H₀ ≤ H → AscendingHNNTelescope H H' t → P H → P H') : P ⊤ := by
  have all (h : ι → Q →* Multiplicative ℤ) (ker : ∀ x, H₀ ≤ (h x).ker) : P (⨅ x, (h x).ker) → P ⊤ := by
    have := Fintype.ofFinite ι
    suffices ∀ s : Finset ι, P (s.inf fun x => (h x).ker) → P ⊤ by simpa [Finset.inf_eq_iInf] using this .univ
    refine Finset.induction id fun x s _ ih k => ih ?_
    have le := Finset.le_inf (s := s) fun x _ => ker x
    rw [Finset.inf_insert] at k
    generalize (s.inf fun x => (h x).ker) = H at *
    obtain ⟨a, e⟩ := (H.map (h x)).isCyclic_iff_exists_zpowers_eq_top.1 inferInstance
    obtain ⟨t, m, rfl⟩ := Subgroup.mem_map.1 (e.le (Subgroup.mem_zpowers a))
    have gen (q) (m : q ∈ H) : ∃ z : ℤ, h x t ^ z = h x q := e.ge ⟨q, m, rfl⟩
    by_cases z : h x t = 1
    · rwa [inf_of_le_right fun q m => by simpa [z, eq_comm] using gen q m] at k
    refine next _ _ t (le_inf (ker x) le) ⟨inf_le_right, m, fun q n => ⟨(h x).normal_ker.conj_mem _ n.1 _, H.mul_mem (mul_mem m n.2) (inv_mem m)⟩,
      fun q n => ?_, h x, fun _ n => n.1, z⟩ k
    obtain ⟨z, e⟩ := gen q n
    exact ⟨-z, 0, by simpa [e] using mul_mem n (zpow_mem m (-z))⟩
  obtain m | ⟨y, u⟩ := un
  · refine all h ker ?_
    convert zero m
    refine le_antisymm (fun q k => ?_) (le_iInf ker)
    obtain ⟨n, k⟩ := big q (by simpa using k)
    rwa [mul_mem_cancel_right (inv_mem (pow_mem m n)), mul_mem_cancel_left (pow_mem m n)] at k
  have u := Int.isUnit_mul_self u
  have this (x) : ∃ c : Q →* Multiplicative ℤ, ∀ q, q ∈ c.ker ↔ (h x q).toAdd = (h x τ).toAdd * (h y τ).toAdd * (h y q).toAdd :=
    ⟨h x / h y ^ ((h x τ).toAdd * (h y τ).toAdd), fun q => div_eq_one (a := h x q)⟩
  choose c e using this
  have le (x) : H₀ ≤ (c x).ker := fun q m => (e ..).2 (by simp [ker _ q m])
  refine all c le (first _ ⟨le_iInf le, Subgroup.mem_iInf.2 fun x => (e ..).2 (by rw [mul_assoc, u, mul_one]), up,
    fun q m => ⟨-((h y τ).toAdd * (h y q).toAdd), big _ fun x => Multiplicative.toAdd.injective ?_⟩, h y, ker y, fun z => by simp [z] at u⟩)
  rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, (e x q).1 (Subgroup.mem_iInf.1 m x), toAdd_one, smul_eq_mul]; ring

theorem IwahoriDatum.thick {p N : ℕ} {K : Type} [Field K] [NumberField K] [IsNoetherian R W] {Q I C : Subgroup (GA K N)} {L τ} (w : IwahoriDatum (wild p K) Q I C L τ)
    (cl : IsClosed (Q : Set (GA K N))) (off : ∀ g, part (wild p K)ᶜ g ∈ Q) {σ : Representation R Q W} (triv : ∀ q : Q, q.1 ∈ C → σ q = 1) :
    Thick p (.of (rep σ ⊤)) := by
  have D : Dec σ I C L := ⟨w.isOpen, w.le, w.normal, w.sub, w.dec, triv⟩
  obtain ⟨s, sec⟩ := BorelIwasawa.tower.exists_sec cl
  have op : IsOpen (I.subgroupOf Q : Set Q) := (Subgroup.isOpen_mono w.le w.isOpen).preimage continuous_subtype_val
  have sm : ∀ᶠ q in 𝓝 1, σ q = 1 := Filter.mem_of_superset ((w.isOpen.preimage continuous_subtype_val).mem_nhds C.one_mem) triv
  obtain ⟨I₀, co, eq⟩ := w.co
  have cpt : ∃ E, IsCompact E ∧ ∀ i ∈ I, ∃ q : Q, q.1 ∈ I ∧ i * q ∈ E := ⟨_, co.compact, fun i m => ⟨⟨_, inv_mem (off i)⟩, inv_mem (w.le (w.off i)), by
    rw [← eq_mul_inv_of_mul_eq (part_mul_compl (wild p K) i)]; exact eq.le m⟩⟩
  have base : Thick p (.of (fixRep σ I C)) := by
    obtain ⟨P, a, b, c⟩ := D.exists_cut cpt
    have at_ : IsAt (wild p K) (.of (fixRep σ I C)) := by
      refine ⟨fun f => ((continuous_inv.tendsto' (1 : GA K N) 1 inv_one).eventually (Mem.smooth f.1.2)).mono fun x e => Subtype.ext (Subtype.ext (funext e)),
        fun x => LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
      have this (a) : f.1.1 a = f.1.1 (part (wild p K) a) := by rw [← f.2 _ (w.off a) (part _ a), part_mul_compl]
      change f.1.1 (_⁻¹ * g) = f.1.1 (x⁻¹ * g)
      rw [this, this (x⁻¹ * g)]; simp only [map_mul, map_inv, part_part, Set.inter_self]
    subst eq
    exact .ind ⟨at_, co, a, b, c⟩
  obtain ⟨ι, _, h, a, b, c⟩ := w.hts
  refine ascendingHNN_induction (H₀ := I.subgroupOf Q) (τ := τ) (P := fun H => Thick p (.of (rep σ H))) h a b c w.up (fun m => ?_) (fun H h => ?_) fun H H' t le h => ?_
  · obtain ⟨Φ, bij, hΦ⟩ := D.zero w.down w.small m
    exact (thick_congr Φ bij hΦ).1 base
  · obtain ⟨U, Φ, T, hU, hΦ⟩ := D.first cpt w.down w.small h sec cl op sm
    exact T.thick hU hΦ base
  · obtain ⟨U, Φ, T, hU, hΦ, -⟩ := h.tel sec cl (Subgroup.isOpen_mono le op) sm
    exact T.thick hU hΦ

end ArtinAllFields.EF.Op.Th
