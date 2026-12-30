import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.AuxiliarySets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R] {S U : Lev D.K}

variable (S) in
structure Roomy (γ : D.GK) : Prop where
  good : D.IsGoodModulus S.S
  two : ∃ v ∈ S.S \ D.pR, ∃ v' ∈ S.S \ D.pR, ∃ τ ∈ v.I, ∃ τ' ∈ v'.I, AreTame S ![(γ : 𝔾 p), τ, τ']
  dec : ∀ w ∈ S.S \ pPlaces p, ∃ (g : Fin 2 → D.GK) (a : Fin 2 → Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]),
    ∀ i, ↑(g i) ∈ w.D ∧ a i (toCl _ _ γ) = 1 ∧ ∀ j, a i (toCl _ _ (g j)) = 1 ↔ i ≠ j

namespace HartogsAlgebra
open Fix.AA
variable {T Q : Set (Place p)} {v w : Place p} {γ : D.GK}

theorem exists_comb {G A : Type} [Group G] [TopologicalSpace G] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (a b : G →ₜ* Multiplicative A) (s t : A) : ∃ c : G →ₜ* Multiplicative A, ∀ g, c g = .ofAdd (s * (a g).toAdd - t * (b g).toAdd) :=
  ⟨⟨.mk' (fun g => .ofAdd (s * (a g).toAdd - t * (b g).toAdd)) fun x y => by rw [← ofAdd_add]; simp only [map_mul, toAdd_mul]; ring_nf,
    continuous_ofAdd.comp ((continuous_const.mul (continuous_toAdd.comp a.continuous)).sub (continuous_const.mul (continuous_toAdd.comp b.continuous)))⟩,
    fun _ => rfl⟩

theorem exists_int {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (a : G →ₜ* Multiplicative ℚ_[p]) :
    ∃ b : G →ₜ* Multiplicative ℤ_[p], ∀ g, b g = 1 ↔ a g = 1 := by
  have k := continuous_toAdd.comp a.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn k.continuousOn
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have c0 : c ≠ 0 := norm_pos_iff.1 (((norm_nonneg _).trans (hC 1 trivial)).trans_lt hc)
  let f (g : G) : ℤ_[p] := ⟨(a g).toAdd / c, by rw [norm_div]; exact div_le_one_of_le₀ ((hC g trivial).trans hc.le) (norm_nonneg _)⟩
  have e (g) : (f g : ℚ_[p]) = (a g).toAdd / c := rfl
  refine ⟨⟨.mk' (fun g => .ofAdd (f g)) fun x y => show f _ = f x + f y from PadicInt.ext (by simp [e, add_div]), (k.div_const c).subtype_mk _⟩,
    fun g => show f g = 0 ↔ _ from ?_⟩
  rw [← PadicInt.coe_eq_zero, e]; simp [c0]

theorem tame_snoc {n} {g : Fin n → 𝔾 p} (h : AreTame U g) (hT : pPlaces p ⊆ T) (hv : v ∉ pPlaces p) {a : Cl D.K.toSubgroup U.S →ₜ* _}
    (o : Off T v a) {x} (one : a (cl _ _ x) = .ofAdd 1) (z : ∀ i, a (cl _ _ (g i)) = 1) : AreTame U (Fin.snoc g x) := by
  have P (w) (m : w ∈ pPlaces p) := o w (hT m) fun k => hv ((prime_iff (isLevel_pPlaces _).stable k).1 m)
  refine Fin.lastCases ⟨a, P, by simpa, Fin.lastCases (by simp) (by simp [z])⟩ fun i => ?_
  obtain ⟨b, b1, b2, b3⟩ := h i
  obtain ⟨c, e⟩ := exists_comb b a 1 (b (cl _ _ x)).toAdd
  exact ⟨c, fun w m y d => by simp [e, b1 w m y d, P w m y d], by simp [e, z, b2], Fin.lastCases (by simp [e, one]) (by simpa [e, z] using b3)⟩

theorem apart (h : IsStable D.K T) (a : w ∉ T) (b : v ∈ T) : w ∉ v.prime D.K := fun k => a ((prime_iff h k).2 b)

namespace Spare
variable (s : Spare D.K U.S T) (hT : pPlaces p ⊆ T) (wT : w ∈ T) (wU : w ∉ U.S) (hγ : w.IsFrob D.K γ) {q : Marked p}
include s hT

theorem snoc {n} {g : Fin n → 𝔾 p} (h : AreTame U g) (hq : q.IsDeep D.K) (m : q.w ∈ U.S)
    (z : ∀ i, ∃ w ∈ T, w ∉ q.w.prime D.K ∧ g i ∈ w.D) : AreTame U (Fin.snoc g q.τ) :=
  let ⟨_, o, e⟩ := s.tau q hq m
  tame_snoc h hT hq.moving.not_mem_pPlaces o e fun i => let ⟨w, a, b, c⟩ := z i; o w a b _ c

include wT wU hγ
theorem one : AreTame U ![(γ : 𝔾 p)] := by
  obtain ⟨a, o, e, -⟩ := s.frob w wT γ hγ
  simpa using tame_snoc (g := ![]) (·.elim0) hT (fun h => wU (U.level.2 h)) o e (·.elim0)

theorem two (hq : q.IsDeep D.K) (m : q.w ∈ U.S) : AreTame U ![(γ : 𝔾 p), q.τ] := by
  simpa using s.snoc hT (s.one hT wT wU hγ) hq m (Fin.forall_fin_one.2 ⟨w, wT, apart U.level.stable wU m, hγ.mem_D⟩)

theorem three (hq : q.IsDeep D.K) (m : q.w ∈ U.S) (t : q.w ∈ T) : AreTame U ![(γ : 𝔾 p), q.τ, q.φ] := by
  obtain ⟨a, o, e, i⟩ := s.frob _ t _ hq.isFrob
  simpa using tame_snoc (s.two hT wT wU hγ hq m) hT hq.moving.not_mem_pPlaces o e
    (Fin.forall_fin_two.2 ⟨o w wT (apart U.level.stable wU m) _ hγ.mem_D, i _ hq.isTau.1.1⟩)
end Spare

theorem exists_marked (h : w.IsDeep D.K) : ∃ q : Marked p, q.w = w ∧ q.IsDeep D.K :=
  let ⟨q, e, o⟩ := h.1.exists_marked D.K; ⟨q, e, o, e ▸ h⟩

structure Fine (𝔫 : Ideal (𝔸 D.B Λ S)) (w : Place p) : Prop where
  good : D.Good w
  deep : w.IsDeep D.K
  ell : ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ ≠ 0
  eul : ∀ φ : D.GK, w.IsFrob D.K φ → ∀ P : Λ[X], P.coeff 0 = 1 → at' D.B S φ P ∉ 𝔫

theorem good_union (h : D.IsGoodModulus T) (hQ : IsPrimeSet D.K Q) (k : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) : D.IsGoodModulus (T ∪ Q) :=
  ⟨⟨h.toIsLevel.union hQ, h.R_subset.trans Set.subset_union_left⟩, fun w m n => m.elim (h.good w · n) fun m => (k w m).1,
    fun w m n => m.elim (h.deep w · n) fun m => (k w m).2⟩

variable (𝔫 : Ideal (𝔸 D.B Λ S)) [𝔫.IsPrime] (le : (S.edge D.B).𝕀 Λ ≤ 𝔫)
include le

theorem exists_class : ∃ 𝒞 : Set (Cl D.K.toSubgroup S.S), (∀ g : D.GK, ∃ a : D.GK, eps p a = 1 ∧ toCl _ _ a ∈ 𝒞 ∧ toCl _ _ (g * a) ∈ 𝒞) ∧
    ∀ w ∉ S.S, Nice 𝒞 w → Fine 𝔫 w := by
  obtain ⟨l, hl⟩ : ∃ l : D.Γ →ₜ* Multiplicative ℚ_[p], ∀ g : D.GK, l (D.toΓ g) = .ofAdd (D.B.ell g) := ⟨_, (LagrangianBundles.Lev.hasEll (⊥ : LagrangianBundles.Lev D)).1⟩
  refine ⟨{g | l (D.clToΓ S.level.2 g) ≠ 1 ∧ Torus.ofCl _ _ g ∉ fix 𝔫}, ?_, fun w n ⟨d, φ, f, c⟩ => ?_⟩
  · refine avoid ((epsKer p).subgroupOf D.K) (l.comp D.toΓ).ker ((fix 𝔫).comap (toTorus _ _).toMonoidHom)
      (fun g n n0 h => ?_) (fun g n n0 h => fix_sat 𝔫 le n0 (by rwa [← map_pow])) (fun h => ?_) fun h => ?_
    · rwa [MonoidHom.mem_ker, map_pow, pow_eq_one_iff_left n0] at h
    · obtain ⟨x, -, m, ne⟩ := D.B.exists_ell_ne D.K (D.B.place_mem 1)
      obtain ⟨g, -, ε, e⟩ := D.exists_toΓ_eq (D.toΓ ⟨x, m⟩)
      exact ne ((hl ⟨x, m⟩).symm.trans ((congrArg l e).symm.trans (h ε)))
    · obtain ⟨a, ε, c, -⟩ := exists_mul_mem_classes (D := D.toR) 𝔫 le 1
      exact c.2 (h ε)
  have e {ψ : D.GK} (h : w.IsFrob D.K ψ) : toCl _ S.S φ = toCl _ _ ψ := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_I n (f.isFrob_iff.1 h).1
  refine ⟨⟨fun h => n (S.level.2 h), φ, f.mem_D, φ.2, fun h => c.1 ((congrArg l h).trans (map_one l))⟩, d, fun ψ h z => ?_, fun ψ h P o m => ?_⟩ <;> rw [e h] at c
  exacts [c.1 ((hl ψ).trans z), c.2 (fix_poly 𝔫 le o m)]

theorem exists_room (hT : IsLevel D.K T) (sub : S.S ⊆ T) (hR : D.R ⊆ T) (wT : w ∈ T) (hγ : w.IsFrob D.K γ) (hℓ : D.B.ell γ = 0) :
    ∃ Q, IsPrimeSet D.K Q ∧ (∀ v ∈ Q, v ∉ T ∧ Fine 𝔫 v) ∧ ∀ U : Lev D.K, Q ⊆ U.S →
      Spare D.K U.S T ∧ (D.IsGoodModulus U.S → U.S ⊆ T ∪ Q → w ∉ U.S → Roomy U γ) := by
  obtain ⟨𝒞, rich, fine⟩ := exists_class 𝔫 le
  obtain ⟨F, a⟩ := exists_indic D.p_ne_two D.K_complex rich hT sub hT.1 subset_rfl
  have h1 := hT.union a.primeSet
  obtain ⟨G, b⟩ := exists_indic D.p_ne_two D.K_complex rich h1 (fun _ h => .inl (sub h)) h1.1 subset_rfl
  have h2 := h1.union b.primeSet
  obtain ⟨Q, hQ, nice, sp⟩ := exists_spare D.p_ne_two D.K_complex h2 (fun _ h => .inl (.inl (sub h))) rich
  have all : ∀ v ∈ ram F ∪ ram G ∪ Q, v ∉ T ∧ Fine 𝔫 v := fun v m => by
    suffices v ∉ T ∧ Nice 𝒞 v from ⟨this.1, fine v (fun h => this.1 (sub h)) this.2⟩
    rcases m with (m | m) | m
    exacts [a.nice v m, (b.nice v m).imp_left (mt .inl), (nice v m).imp_left (mt fun h => .inl (.inl h))]
  refine ⟨_, (a.primeSet.union b.primeSet).union hQ, all, fun U QU => ?_⟩
  have s' := sp _ U.level.stable fun _ h => QU (.inr h)
  have s : Spare D.K U.S T := s'.anti fun _ h => .inl (.inl h)
  refine ⟨s, fun good UT wU => ⟨good, ?_, fun v m => ?_⟩⟩
  · obtain ⟨v, m⟩ := a.ne
    obtain ⟨v', m'⟩ := b.ne
    obtain ⟨q, rfl, hq⟩ := exists_marked (a.nice v m).2.1
    obtain ⟨q', rfl, hq'⟩ := exists_marked (b.nice v' m').2.1
    have k {v} (m : v ∈ ram F ∪ ram G) : v ∈ U.S \ D.pR := ⟨QU (.inl m), fun h => (all v (.inl m)).1 (Set.union_subset hT.2 hR h)⟩
    refine ⟨_, k (.inl m), _, k (.inr m'), _, hq.isTau.1.1, _, hq'.isTau.1.1, ?_⟩
    simpa using s'.snoc h2.2 (s.two hT.2 wT wU hγ hq (k (.inl m)).1) hq' (k (.inr m')).1 (Fin.forall_fin_two.2
      ⟨⟨w, .inl (.inl wT), apart U.level.stable wU (k (.inr m')).1, hγ.mem_D⟩, q.w, .inl (.inr m),
        fun h => (b.nice _ m').1 (.inr ((prime_iff a.primeSet.stable h).1 m)), q.w.I_le_D hq.isTau.1.1⟩)
  obtain ⟨q, rfl, hq⟩ := exists_marked (good.deep v m.1 m.2)
  obtain ⟨f, f1, f2, f3⟩ : ∃ f : Cl D.K.toSubgroup U.S →ₜ* Multiplicative ℤ_[p], f (cl _ _ γ) = 1 ∧ f (cl _ _ q.τ) = 1 ∧ f (cl _ _ q.φ) ≠ 1 := by
    rcases UT m.1 with t | t
    · obtain ⟨f, -, e, z⟩ := s.three hT.2 wT wU hγ hq m.1 t 2
      exact ⟨f, z 0 (by decide), z 1 (by decide), e.trans_ne (by simp)⟩
    obtain ⟨f, hf⟩ := exists_int (D.B.ellOn (toCl D.K.toSubgroup U.S))
    have e {g} (m : g ∈ D.K.toSubgroup) : f (cl _ _ g) = 1 ↔ D.B.ell g = 0 := by rw [hf, cl_of_mem m, Base.HasEll.ellOn_apply, ofAdd_eq_one]
    exact ⟨f, (e γ.2).2 hℓ, (e hq.isTau.1.2).2 (D.B.ell_unr m.2 hq.isTau.1.1), (e hq.isFrob.1).not.2 ((all _ t).2.ell ⟨_, hq.isFrob.1⟩ hq.isFrob)⟩
  obtain ⟨t, o, t2⟩ := s.tau q hq m.1
  have t1 := o w wT (apart U.level.stable wU m.1) _ hγ.mem_D
  obtain ⟨c, e⟩ := exists_comb t f (f (cl _ _ q.φ)).toAdd (t (cl _ _ q.φ)).toAdd
  refine ⟨![⟨_, hq.isTau.1.2⟩, ⟨_, hq.isFrob.1⟩], ![c, f], Fin.forall_fin_two.2 ⟨⟨q.w.I_le_D hq.isTau.1.1, ?_⟩, hq.isFrob.mem_D, ?_⟩⟩ <;>
    simp [← cl_coe, e, t1, t2, f1, f2, f3, mul_comm]

end HartogsAlgebra

open HartogsAlgebra in
theorem exists_roomy [IsLocalRing R] (x : 𝔸 D.B Λ S →+* R) {T : Lev D.K} (hT : D.IsGoodModulus T.S) (h : S.S ⊆ T.S) {q : Marked p}
    (hq : q.IsDeep D.K) (hm : q.w ∈ T.S \ pPlaces p) {w} (hw : w ∉ T.S) (hg : D.Good w) (hd : w.IsDeep D.K) {γ : D.GK}
    (hγ : w.IsFrob D.K γ) (hℓ : D.B.ell γ = 0) :
    ∃ T' : Lev D.K, T.S ⊆ T'.S ∧ Roomy T' γ ∧ AreTame T' ![(γ : 𝔾 p), q.τ, q.φ] ∧
      (∀ v ∈ T'.S \ (pPlaces p ∪ q.w.prime D.K), ∃ τ ∈ v.I, AreTame T' ![(γ : 𝔾 p), q.τ, q.φ, τ]) ∧
      ∀ v ∈ T'.S \ T.S, ∀ φ : D.GK, v.IsFrob D.K φ → ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P)) := by
  obtain ⟨𝔫, mx, le⟩ := ((maximalIdeal R).comap x).exists_le_maximal Ideal.IsPrime.ne_top'
  have lv := T.level.union (w.isPrimeSet_prime _)
  have wT : w ∈ T.S ∪ w.prime D.K := .inr (w.mem_prime_self _)
  obtain ⟨Q, hQ, fine, k⟩ := exists_room 𝔫 ((IsAdicComplete.le_jacobson_bot _).trans (sInf_le ⟨bot_le, mx⟩)) lv (fun _ m => .inl (h m))
    (fun _ m => .inl (hT.R_subset m)) wT hγ hℓ
  have good := good_union hT hQ fun v m => ⟨(fine v m).2.1, (fine v m).2.2⟩
  let U : Lev D.K := ⟨_, good.toIsLevel⟩
  obtain ⟨s, r⟩ := k U Set.subset_union_right
  have wU : w ∉ U.S := not_or_intro hw fun m => (fine w m).1 wT
  have t := s.three lv.2 wT wU hγ hq (.inl hm.1) (.inl hm.1)
  refine ⟨U, Set.subset_union_left, r good (fun _ => .imp_left .inl) wU, t, fun v m => ?_,
    fun v m φ f P o => not_not.1 fun n => (fine v (m.1.resolve_left m.2)).2.eul φ f P o (le n)⟩
  obtain ⟨q', rfl, hq'⟩ := exists_marked (good.deep v m.1 fun h => m.2 (.inl h))
  have n : q.w ∉ q'.w.prime D.K := fun h => m.2 (.inr (Place.prime_eq_of_mem h ▸ Place.mem_prime_self _ _))
  refine ⟨_, hq'.isTau.1.1, ?_⟩
  simpa using s.snoc lv.2 t hq' m.1 (Fin.cases ⟨w, wT, apart U.level.stable wU m.1, hγ.mem_D⟩ (Fin.forall_fin_two.2
    ⟨⟨_, .inl hm.1, n, q.w.I_le_D hq.isTau.1.1⟩, _, .inl hm.1, n, hq.isFrob.mem_D⟩))

end ArtinSoluble.L.Rep
