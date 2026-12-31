import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.LevelCochains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.ChartNorm
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.TowerCechCohomology
open CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n I : Type} [Fintype n]
  {U U' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L L' : Submodule ℤ (n × X.Φ → ℂ)}
  {g g' τ τ' : Set (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {B B' : Submodule (𝓞 k) (n → Af k)} {r : ℕ} {S : Smoothing k n}

def chr (y : n → Af k) : AddChar (n → Af k) ℂ := (psi k).compAddMonoidHom (.mk' (y ⬝ᵥ ·) (dotProduct_add y))
theorem chr_apply (y t : n → Af k) : chr y t = psi k (y ⬝ᵥ t) := rfl

theorem exists_quot (c : IsCompact (B : Set (n → Af k))) (o : IsOpen (B' : Set (n → Af k))) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (π : B →+ Q), Function.Surjective π ∧ (∀ b, π b = 0 ↔ b.1 ∈ B') ∧
    ∀ y, (∀ b ∈ B, b ∈ B' → chr y b = 1) → ∃ χ : AddChar Q ℂ, ∀ b, χ (π b) = chr y b := by
  let N : AddSubgroup B := (B'.comap B.subtype).toAddSubgroup
  have : CompactSpace B := isCompact_iff_compactSpace.1 c
  have := N.quotient_finite_of_isOpen (o.preimage continuous_subtype_val)
  exact ⟨B ⧸ N, inferInstance, .ofFinite _, QuotientAddGroup.mk' N, QuotientAddGroup.mk_surjective, QuotientAddGroup.eq_zero_iff, fun y h =>
    ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N ((chr y).toAddMonoidHom.comp B.subtype.toAddMonoidHom) fun b => h b b.2), fun _ => rfl⟩⟩

theorem Lev.le (l' : Lev L' B') (l : Lev L B) (le : B' ≤ B) : L' ≤ L := fun a ha => by
  obtain ⟨x, h, rfl⟩ := l'.rat ha; exact (l.mem x).2 (le h)

theorem exists_dec (l : Lev L B) (l' : Lev L' B') (le : B' ≤ B) : ∃ (J : Type) (_ : Fintype J) (y : J → n → Af k) (χ : J → AddChar L ℂ),
    (∀ j x h, χ j ⟨emb X.Φ x, h⟩ = chr (y j) (X.co x)) ∧ (∀ j, ∀ b ∈ B', chr (y j) b = 1) ∧ (∀ i j, (∀ b ∈ B, chr (y i) b = chr (y j) b) → i = j) ∧
    ∀ g G, IsAff L g → IsReg L' g G → ∃ H : J → (n × X.Φ → ℂ) → ℂ, (∀ j, H j ∈ bundle (χ j) g) ∧ ∀ z ∈ g, ∑ j, H j z = G z := by
  classical
  obtain ⟨Q, _, _, π, sur, ker, lift⟩ := exists_quot l.compact l'.isOpen
  have (χ : AddChar Q ℂ) : ∃ y, ∀ b, χ (π b) = chr y b.1 := by
    let Y : AddSubgroup (AddChar Q ℂ) := .ofSub {χ | ∃ y, ∀ b, χ (π b) = chr y b.1} ⟨0, 0, by simp [chr_apply]⟩ fun _ ⟨y, a⟩ _ ⟨z, b⟩ =>
      ⟨y + -z, fun t => by rw [AddChar.add_apply, AddChar.neg_apply, ← map_neg, a, b]; simp [chr_apply, AddChar.map_add_eq_mul]⟩
    refine (QuotientAddGroup.eq_zero_iff (N := Y) χ).1 (AddChar.forall_apply_eq_zero.1 fun f => ?_)
    obtain ⟨b, e⟩ := AddChar.doubleDualEmb_bijective.2.comp sur (f.compAddMonoidHom (QuotientAddGroup.mk' Y))
    replace e (χ : AddChar Q ℂ) : χ (π b) = f χ := DFunLike.congr_fun e χ
    rw [← e, (ker b).2 ((perp B'.toAddSubgroup l'.compact l'.isOpen).2.2 b fun y h => ?_), χ.map_zero_eq_one]
    obtain ⟨χ, h⟩ := lift y fun b _ => h b
    rw [← chr_apply, ← h, e, (QuotientAddGroup.eq_zero_iff (N := Y) χ).2 ⟨y, h⟩, f.map_zero_eq_one]
  choose y hy using this
  obtain ⟨ω, hω⟩ : ∃ ω : L →+ Q, ∀ x h, ω ⟨emb X.Φ x, h⟩ = π ⟨X.co x, (l.mem x).1 h⟩ := by
    choose x m e using fun a : L => l.rat a.2
    exact ⟨π.comp ((X.co.comp (.mk' x fun a b => X.emb_injective (by simp [e]))).codRestrict B m),
      fun z h => congrArg π (Subtype.ext (congrArg X.co (X.emb_injective (e ⟨_, h⟩))))⟩
  have : Function.Surjective ω := sur.forall.2 fun b => by
    obtain ⟨x, hx : X.co x - b ∈ B'⟩ := (dense X).exists_mem_open (l'.isOpen.preimage (continuous_sub_right b.1)) ⟨b, by simp⟩
    exact ⟨⟨_, (l.mem x).2 (by simpa using B.add_mem (le hx) b.2)⟩, by rwa [hω, ← sub_eq_zero, ← map_sub, ker]⟩
  choose σ hσ using this
  have k0 : ∀ a : L, ω a = 0 → a.1 ∈ L' := fun ⟨a, h⟩ => by obtain ⟨x, -, rfl⟩ := l.rat h; rw [hω, ker]; exact (l'.mem x).2
  refine ⟨AddChar Q ℂ, inferInstance, y, (·.compAddMonoidHom ω), fun j x h => (congrArg j (hω x h)).trans (hy j _),
    fun j b h => by rw [← hy j ⟨b, le h⟩, (ker _).2 h, j.map_zero_eq_one],
    fun i j h => DFunLike.ext _ _ (sur.forall.2 fun b => by rw [hy, hy, h b b.2]), fun g G hg hG => ?_⟩
  have per {z} (hz : z ∈ g) (a b : L) (e : ω a = ω b) : G (z + a) = G (z + b) := by
    have m := (hg.add_mem_iff b.2).2 hz
    simpa using hG.periodic (k0 (a - b) (by rw [map_sub, e, sub_self])) m ((hg.add_mem_iff (a - b).2).2 m)
  refine ⟨fun j => ∑ q, (j (-q) / Fintype.card Q) • fun z => G (z + σ q), fun j => ⟨⟨L', l'.le l le,
    Finset.sum_induction _ _ (fun _ _ => .add) (by simpa using hG.smul 0) fun q _ =>
      (isReg_translate hg (l'.le l le) (l.level.tors.trans l'.level.tors.symm) hG (σ q).2).smul _⟩, fun a z hz => ?_⟩, fun z hz => ?_⟩ <;>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (ω a)) _ _ fun q => ?_
    rw [per hz (σ _) (a + σ q) (by simp [hσ]), ← mul_assoc, ← mul_div_assoc, AddChar.compAddMonoidHom_apply, ← j.map_add_eq_mul]
    simp [add_assoc]
  · rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.sum_div, AddChar.sum_apply_eq_ite, ite_div, per hz (σ 0) 0 (by simp [hσ])]

theorem IsLevelChart.add_mem (h : IsLevelChart L g τ U) (l : Lev L B) : ∀ x ∈ U, ∀ b ∈ B, x + b ∈ U := fun x hx => have cl := h.isTube.isClopen
  of_rat X l.isOpen (continuous_const_add x).continuousOn cl.1 fun b hb => of_rat X cl.2 (continuous_add_const (X.co b)).continuousOn cl.1 (fun x hx => by
    obtain ⟨c, -, rfl, -⟩ := h.2
    rw [← map_add, h.mem, map_add]; exact c.add_mem_tube ((h.mem x).1 hx) ((l.mem b).2 hb)) x hx

theorem IsLevelChart.gen (h : IsLevelChart L g τ U) {x} (hx : X.co x ∈ U) : emb X.Φ x ∈ g := by
  obtain ⟨c, rfl, rfl, -⟩ := h.2; exact c.tube_subset_gen ((h.mem x).1 hx)

theorem IsLevelChart.eigen (h : IsLevelChart L g τ U) (l : Lev L B) {χ : AddChar L ℂ} {y} (e : ∀ x h, χ ⟨emb X.Φ x, h⟩ = chr y (X.co x)) (m : G ∈ bundle χ g)
    (v : IsAvatarOn U F G) : ∀ x ∈ U, ∀ b ∈ B, F (x + b) = X.ι (chr y b) * F x := fun x hx => by
  have c := v.1.continuousOn
  refine of_rat X (f := fun b => (F (x + b), X.ι (chr y b) * F x)) l.isOpen ((c.comp (continuous_const_add x).continuousOn (h.add_mem l x hx)).prodMk
    (((psi_const.comp X.ι).continuous.comp (continuous_const.dotProduct continuous_id)).mul continuous_const).continuousOn) isClosed_diagonal fun b hb =>
    of_rat X (f := fun x => (F (x + X.co b), X.ι (chr y (X.co b)) * F x)) h.isTube.isClopen.2
      ((c.comp (continuous_add_const _).continuousOn fun x hx => h.add_mem l x hx _ hb).prodMk (continuousOn_const.mul c)) isClosed_diagonal (fun x hx => ?_) x hx
  simp only [mem_diagonal_iff]
  rw [v.2 x hx, ← map_add, v.2 _ (by rw [map_add]; exact h.add_mem l _ hx _ hb), map_add, m.2 ⟨_, (l.mem b).2 hb⟩ _ (h.gen hx), e, map_mul]

theorem IsLevelChart.up (h : IsLevelChart L' g τ U) (l : Lev L B) (le : L' ≤ L) (st : ∀ x ∈ U, ∀ b ∈ B, x + b ∈ U) :
    ∃ d : Chart X.ι L, d.gen ⊆ g ∧ IsLevelChart L d.gen d.tube U := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h.2
  refine (exists_up c l.level.lat le (l.level.tors.trans h.1.symm) fun z hz a ha => ?_).imp fun d e =>
    ⟨e.1, l.level.tors, d, rfl, rfl, by simp only [CMTypeData.tube, e.2]⟩
  obtain ⟨x, hx, rfl⟩ := h.rat hz
  obtain ⟨b, hb, rfl⟩ := l.rat ha
  rw [← map_add, ← h.mem, map_add]; exact st _ hx _ hb

variable (S) in
def transM : Submodule (𝓞 k) (n → Af k) where
  carrier := S.trans
  zero_mem' := ⟨fun _ _ _ => rfl, S.Λ.zero_mem⟩
  add_mem' a b := ⟨fun i w h => (congrArg₂ (· + ·) (a.1 i w h) (b.1 i w h)).trans (add_zero 0), S.Λ.add_mem a.2 b.2⟩
  smul_mem' c x a := by
    have e (i : n) (w : Pl k) : (c • x) i w = c • x i w := (Algebra.smul_def c (x i w)).symm
    exact ⟨fun i w h => by rw [e, a.1 i w h, smul_zero], by simp only [e]; exact S.Λ.smul_mem c a.2⟩

theorem exists_inv (o : IsOpen (B : Set (n → Af k))) {t} (ht : t ∈ S.trans) {b} (hb : b ∉ S.w.asIdeal) :
    ∃ u ∈ S.trans, t - b • u ∈ B := by
  obtain ⟨c, e, he, h⟩ := S.w.isMaximal.exists_inv hb
  obtain ⟨m, m0, hm⟩ := (hasBasis_box 0).mem_iff.1 (o.mem_nhds B.zero_mem)
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => ((Ad.tendsto_pow he).mul_const (t i S.w)).eventually_mem
    ((Ad.isClopen_v S.w (Nat.cast_ne_zero.2 m0)).2.mem_nhds (by simp))).exists
  obtain ⟨d, hd⟩ := Dvd.dvd.trans (a := b) ⟨c, by rw [← h]; ring⟩ (one_sub_dvd_one_sub_pow e j)
  refine ⟨d • t, (transM S).smul_mem d ht, hm ?_⟩
  rw [smul_smul, ← hd, sub_smul, one_smul, sub_sub_cancel]
  refine Ad.mem_box.2 fun i w _ => ?_
  rw [Pi.zero_apply, sub_zero, Pi.smul_apply, Ad.smul_eq, Ad.val_eq, map_mul (Ad.ev w)]
  rcases eq_or_ne w S.w with rfl | ne
  exacts [hj i, by simp [show Ad.ev w (t i) = 0 from ht.1 i w ne]]

theorem exists_mean (hS : S.Good X) : ∃ q : Finset (n → Af k), q.Nonempty ∧ ↑q ⊆ S.trans ∧
    ∀ U F, X.HasSpec S U F → ∀ x ∈ X.core U, ∑ t ∈ q, F (x - t) = 0 := by
  classical
  obtain ⟨m, m0, hm⟩ := (hasBasis_box (0 : Unit → Af k)).eventually_iff.1 ((psi_const.comp_continuous (continuous_apply ())).eventually_eq 0)
  have : ∀ᶠ t : n → Af k in 𝓝 0, ∀ y ∈ S.Y, Valued.v (y ⬝ᵥ fun i => Ad.ev S.w (t i)) ≤ S.w.valuation k m :=
    hS.Y_compact.eventually_forall_of_forall_eventually fun y _ => by
      have := Ad.continuous_ev S.w
      have c : Continuous fun z : (n → Af k) × (n → S.w.adicCompletion k) => z.2 ⬝ᵥ fun i => Ad.ev S.w (z.1 i) := by fun_prop
      exact ((Ad.isClopen_v S.w (Nat.cast_ne_zero.2 m0)).2.preimage c).mem_nhds (by simp)
  obtain ⟨L, B, l, sub, -⟩ := exists_fine (X := X) this Empty.elim (·.elim)
  obtain ⟨Q, _, _, π, sur, -, lift⟩ := exists_quot (B := transM S) (TowerAvatar.compact_trans hS) l.isOpen
  choose σ hσ using sur
  obtain ⟨q, ne, le, h⟩ : ∃ q : Finset (n → Af k), q.Nonempty ∧ ↑q ⊆ S.trans ∧ ∀ y : n → Af k, (fun i => y i S.w) ∈ S.Y → ∑ t ∈ q, chr y t = 0 := by
    refine ⟨.map ⟨fun q => (σ q).1, Subtype.val_injective.comp (Function.LeftInverse.injective hσ)⟩ .univ, Finset.univ_nonempty.map,
      Finset.forall_mem_map.2 fun q _ => (σ q).2, fun y hy => ?_⟩
    obtain ⟨χ, hχ⟩ := lift y fun t ht hB => (hm (x := fun _ => y ⬝ᵥ t) (Ad.mem_box.2 fun _ w _ => by
      rw [Pi.zero_apply, sub_zero, Ad.val_eq, RingHom.map_dotProduct]
      rcases eq_or_ne w S.w with rfl | ne
      exacts [sub hB _ hy, by simp [show Ad.ev w ∘ t = 0 from funext fun i => ht.1 i w ne]])).trans (psi k).map_zero_eq_one
    refine (Finset.sum_map _ _ _).trans ((Finset.sum_congr rfl fun q _ => (hχ (σ q)).symm.trans (congrArg χ (hσ q))).trans
      (AddChar.sum_eq_zero_iff_ne_zero.2 fun e => hS.Y_zero ?_))
    rw [← add_neg_cancel fun i => y i S.w]
    exact hS.Y_add _ hy (-y) fun t ht => by simpa [e, chr_apply] using (hχ ⟨-t, (transM S).neg_mem ht⟩).symm
  let ν : (n → Af k) →₀ ℂ := ⟨q, fun t => if t ∈ q then 1 else 0, by simp⟩
  have e {t} (h : t ∈ q) : ν t = 1 := if_pos h
  exact ⟨q, ne, le, fun U F f x hx => (Finset.sum_congr rfl fun t ht => by rw [e ht, map_one, one_mul]).trans
    (f ν ⟨le, fun y hy => (Finset.sum_congr rfl fun t ht => by rw [e ht, one_mul, chr_apply]).trans (h y hy)⟩ x hx)⟩

end ArtinSoluble.Z.K.TowerCechCohomology
