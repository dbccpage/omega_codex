import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Division
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [CompleteSpace A] [IsUltrametricDist A]
  {ι : Λ →+* A} {l l' θ θ' : E.𝔸 Λ} {c c' : Vec.Pt K → A} {b : ℤ} {φ : GL (Fin N) K → Λ} {ω ω' : Iwasawa Λ G} {f f' : Chars G C → A}

set_option hygiene false in
local macro "padic" : tactic => `(tactic| (have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C; have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]))

theorem cmType_ne (F : Model 𝔈 K) : cmType K s ≠ .univ := fun e => by
  simpa [cmType, F.side_emb] using Finset.eq_univ_iff_forall.1 e (F.emb (!s, 0))

theorem cont_mono (h : Cont 𝔈 S s b ι l c ω θ f) {b'} (e : b ≤ b') : Cont 𝔈 S s b' ι l c ω θ f :=
  ⟨fun m k => h.hol m fun σ i => e.trans (k σ i), fun m k => h.bdd m fun σ i => e.trans (k σ i), h.isOver,
    h.value.filter_mono (show farOn C 𝔈 S s b' ≤ farOn C 𝔈 S s b from inf_le_inf_left _ (principal_mono.2 fun _ k => ⟨k.1, fun σ i => e.trans (k.2 σ i)⟩))⟩

variable (hι : IsPoint ι)
include hι

theorem cont_add (h : Cont 𝔈 S s b ι l c ω θ f) (k : Cont 𝔈 S s b ι l c ω θ' f') : Cont 𝔈 S s b ι l c ω (θ + θ') (f + f') := by
  padic
  refine ⟨fun m e => (h.hol m e).add (k.hol m e), fun m e r l => ?_, mul_add l .. ▸ h.isOver.add k.isOver, ?_⟩
  · obtain ⟨_, x⟩ := h.bdd m e r l; obtain ⟨_, y⟩ := k.bdd m e r l
    exact ⟨_, fun χ i => norm_add_le_of_le (x χ i) (y χ i)⟩
  filter_upwards [h.value, k.value, MeasureScalarRules.of_near (E.val_add hι h.isOver k.isOver)] with y a b e
  rw [mul_add, e, Pi.add_apply, a, b, mul_add]

theorem cont_mul (h : Cont 𝔈 S s b ι l c ω θ f) (k : Cont 𝔈 S s b ι l' c' ω' θ' f') {L Θ} (e : L * Θ = l * θ * (l' * θ')) :
    Cont 𝔈 S s b ι L (c * c') (ω * ω') Θ (f * f') := by
  padic
  refine ⟨fun m e => (h.hol m e).mul (k.hol m e), fun m e r l => ?_, e ▸ h.isOver.mul k.isOver, ?_⟩
  · obtain ⟨_, x⟩ := h.bdd m e r l; obtain ⟨_, y⟩ := k.bdd m e r l
    exact ⟨_, fun χ i => norm_mul_le_of_le (x χ i) (y χ i)⟩
  filter_upwards [h.value, k.value, MeasureScalarRules.of_near (E.val_mul hι h.isOver k.isOver)] with y a b v
  rw [e, v, Pi.mul_apply, Pi.mul_apply, a, b, hι.ev_mul (p := p)]; ring

theorem cont_smul (h : Cont 𝔈 S s b ι l c ω θ f) (a : Iwasawa Λ G) : Cont 𝔈 S s b ι l c ω (algebraMap _ _ a * θ) fun χ => ev ι a χ * f χ := by
  padic
  have : Cont 𝔈 S s b ι 1 1 1 (algebraMap _ _ a) (ev (C := C) ι a) := by
    refine ⟨fun _ _ => .of_hol (hι.hol_ev (p := p) a), fun _ _ _ _ => hι.bdd.imp fun _ k χ _ => norm_ev_le (p := p) k a χ, ?_, ?_⟩ <;> rw [one_mul]
    · exact Bdry.isOver_algebraMap a
    filter_upwards [MeasureScalarRules.of_near (E.val_algebraMap hι)] with y e
    simp [e, show ev ι 1 y.2 = 1 by simpa using ev_algebraMap ι 1 y.2]
  have := cont_mul hι this h (L := l) (Θ := algebraMap _ _ a * θ) (by ring)
  rwa [one_mul, one_mul] at this

theorem cont_scal (h : Cont 𝔈 S s b ι l c ω θ f) (a : IsScal C F S s b ι l c φ) (a' : IsScal C F S s b ι l' c' φ) {α}
    (u : IsUnit (mu F s S Λ (algebraMap Λ _ ∘ φ) α)) : Cont 𝔈 S s b ι l' c' ω θ f := by
  padic
  obtain ⟨v, -, o, rfl, e⟩ := (a.iff hι ⟨α, u⟩).1 a'
  refine ⟨h.hol, h.bdd, mul_assoc v .. ▸ o.mul h.isOver, ?_⟩
  filter_upwards [h.value, e, MeasureScalarRules.of_near (E.val_mul hι o h.isOver)] with y a b e
  rw [mul_assoc v, e, a, b]; ring

theorem scal_norm (a : IsScal C F S s b ι l c φ) {α} (e : l' * mu F s S Λ (algebraMap Λ _ ∘ φ) α = 1) :
    IsScal C F S s b ι l' (fun y => tn F s (ι ∘ φ) y α) φ := by
  padic
  have u := IsUnit.of_mul_eq_one_right _ e
  obtain ⟨v, hv⟩ := (a.unit.mul u).exists_right_inv
  have o := (a.isOver.choose_spec α).isOver
  refine (a.iff hι ⟨α, u⟩).2 ⟨v, .of_mul_eq_one_right _ hv, o.of_mul_eq_one hv, by linear_combination v * l * e - l' * hv, ?_⟩
  filter_upwards [a.value, MeasureScalarRules.of_near ((E.val_mul hι o (o.of_mul_eq_one hv)).and (E.val_one hι))] with y a m
  rw [a.2, mul_assoc, ← m.1, hv, m.2, mul_one]

theorem cont_div [IsMulTorsionFree G] (F : Model 𝔈 K) (al : IsAlone S) {a : Λ} (h : Cont 𝔈 S s b ι l c ω (a • θ) f) (reg : IsRegular a)
    (cl : IsClosedEmbedding (ι a * ·)) :
    ∃ f', Cont 𝔈 S s b ι l c ω θ f' ∧ ∀ m, (∀ σ ∈ cmType K s, b ≤ m σ) → ∀ χ ∈ hyp C S.π (cmType K s) m, f χ = ι a * f' χ := by
  have e : l * a • θ = algebraMap _ _ (algebraMap Λ (Iwasawa Λ G) a) * (l * θ) := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_left_comm]
  have o : (l * θ).IsOver := isOver_of_mul (a := algebraMap Λ _ a) (fun x y k => Module.Flat.isSMulRegular_of_isRegular (M := E.𝔸 Λ) reg (by
    simpa only [← IsScalarTower.algebraMap_apply, Algebra.smul_def] using k)) (e ▸ h.isOver)
  have v : ∀ᶠ y in farOn C 𝔈 S s b, f y.2 = ι a * (ev ι ω y.2 ^ (y.1.n / 2) * c y.1 * E.val ι (l * θ) y.2) := by
    padic
    filter_upwards [h.value, MeasureScalarRules.of_near ((E.val_mul hι (Bdry.isOver_algebraMap (algebraMap Λ _ a)) o).and (E.val_algebraMap hι))] with y x m
    rw [x, e, m.1, m.2, ev_algebraMap, mul_left_comm]
  let L := LinearMap.mulLeft C (ι a)
  have : IsClosed (LinearMap.range L : Set A) := cl.isClosed_range
  let _ : NontriviallyNormedField C := ⟨(NormedField.exists_one_lt_norm ℂ_[p]).elim fun x h => ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩⟩
  have := ultra_quot (LinearMap.range L)
  have key (m) (hm : ∀ σ ∈ cmType K s, b ≤ m σ) (χ) (i : χ ∈ hyp C S.π (cmType K s) m) : f χ = L (Function.invFun L (f χ)) := by
    have : HolOn (hyp C S.π (cmType K s) m) fun χ => (LinearMap.range L).mkQ (f χ) := fun U x y ε z => by
      obtain ⟨q, H⟩ := h.hol m hm U x y ε z
      refine ⟨q.mapRange (LinearMap.range L).mkQ (map_zero _), fun χ i => ?_⟩
      rw [Chars.poly, Finsupp.sum_mapRange_index fun _ => smul_zero _]
      simp only [← map_smul, ← map_finsuppSum, ← map_sub]
      exact (Submodule.Quotient.norm_mk_le _ _).trans (H χ i)
    exact (Function.invFun_eq (f := L) ((Submodule.Quotient.mk_eq_zero (LinearMap.range L)).1 (this.eq_zero_far al (cmType_ne F) hm
      (v.mono fun y e _ => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, e.symm⟩) χ i))).symm
  refine ⟨fun χ => Function.invFun L (f χ), ⟨fun m hm U x y => approx_of_map L cl.isInducing ((h.hol m hm U x y).congr fun χ i => key m hm χ (x i)),
    fun m hm r l => ?_, o, v.mono fun y e => by rw [e]; exact Function.leftInverse_invFun (f := L) cl.injective _⟩, key⟩
  obtain ⟨k, an⟩ := ContinuousLinearMap.antilipschitz_of_isEmbedding ⟨L, cl.continuous⟩ cl.isEmbedding
  obtain ⟨M, H⟩ := h.bdd m hm r l
  exact ⟨k * M, fun χ i => (an.le_mul_norm (map_zero _) _).trans (mul_le_mul_of_nonneg_left ((congrArg norm (key m hm χ i.1)).ge.trans (H χ i)) k.2)⟩

variable {G' Λ' A' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'}
  [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
  [NormedCommRing A'] [NormedAlgebra C A'] [NormedAlgebra ℂ_[p] A'] [IsScalarTower ℂ_[p] C A'] [CompleteSpace A'] [IsUltrametricDist A']
  {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z, π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)

omit hι in
theorem eventually_dilatedDistribution_comp {φ : GL (Fin N) K → A} (le : φ.support ⊆ Vec.cpt K N)
    (dom : ∃ h c, Under (doms N K s h) c fun x => (algHom (fun _ => b) x.det : ℂ_[p])⁻¹ • φ x) (r : A →A[C] A') :
    ∀ᶠ y in farOn C 𝔈 S s b, ∀ α, tn F s (r ∘ φ) y.1 α = r (tn F s φ y.1 α) := by
  padic
  have alg : ∀ᶠ y in farOn C 𝔈 S s b, IsAlg y.1.χ :=
    (S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)).filter_mono inf_le_left
  filter_upwards [alg, mem_inf_of_right (mem_principal_self _)] with y alg pos α
  obtain ⟨_, _, u⟩ := MeasureScalarRules.under_twist le dom alg pos.2
  let L : A →L[ℂ_[p]] A' := ⟨r.toLinearMap.restrictScalars _, r.continuous⟩
  exact .trans (congrArg (tt F s · _) (funext fun x => (L.map_smul _ _).symm)) (tt_map F u L _)

omit hι in
theorem map_const (a : Λ) : Edge.map hπ j (algebraMap Λ _ a) = algebraMap Λ' _ (j a) := by
  simp only [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), Edge.map_algebraMap]
  simp [← IsScalarTower.algebraMap_apply]

include e hj
omit hι in
theorem map_vec (hf : EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) φ) (α) :
    Edge.map hπ j (mu F s S Λ (algebraMap Λ _ ∘ φ) α) = mu F s S' Λ' (algebraMap Λ' _ ∘ j ∘ φ) α :=
  ((isInt_mu α).map (MeasureScalarRules.cont_algebraMap hf) (isInt_mu α) _ (fun _ => (Edge.extends_map j hπ).mem) fun _ _ =>
    EF.Op.meas_map F s S Λ S' hπ j (fun z _ => e z) hj (fun _ _ => e _) α).trans (congrArg (mu F s S' Λ' · α) (funext fun _ => map_const hπ j _))

theorem cont_map (h : Cont 𝔈 S s b ι l c ω θ f) (a : IsScal C F S s b ι l c φ) (hf : EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) φ)
    {ι' : Λ' →+* A'} (hι' : IsPoint ι') (r : A →A[C] A') (hr : ∀ a, r (ι a) = ι' (j a))
    (ht : ∀ᶠ y in farOn C 𝔈 S' s b, ∀ α, tn F s (r ∘ ι ∘ φ) y.1 α = r (tn F s (ι ∘ φ) y.1 α)) :
    IsScal C F S' s b ι' (Edge.map hπ j l) (r ∘ c) (j ∘ φ) ∧
      Cont 𝔈 S' s b ι' (Edge.map hπ j l) (r ∘ c) (Iwasawa.push _ π (Iwasawa.mapCoeff G j ω)) (Edge.map hπ j θ) fun χ => r (f (χ.comp π)) := by
  have hy {m} {χ : Chars G' C} (i : χ ∈ hyp C S'.π (cmType K s) m) : χ.comp π ∈ hyp C S.π (cmType K s) m := by
    rwa [← show π.comp S.π = S'.π from DFunLike.ext _ _ e] at i
  padic
  have t : Tendsto (fun y : Vec.Pt K × Chars G' C => (y.1, y.2.comp π)) (farOn C 𝔈 S' s b) (farOn C 𝔈 S s b) := by
    refine .inf (.inf (tendsto_id.prodMap (hπ.tendsto C)) (tendsto_principal_principal.2 fun y k u hu => ?_)) (tendsto_principal_principal.2 fun _ k => k)
    rw [← k u hu, ← e u]; rfl
  have re (x) (χ : Chars G C) : r (ev ι x χ) = ev (ι'.comp j) x χ := (hι.map_ev (p := p) r.toAlgHom r.continuous _ _).trans (congrArg (ev · _ _) (RingHom.ext hr))
  have v (n : ℕ) : ∀ᶠ y in farOn C 𝔈 S' s b, ∀ m (x : E.𝔸 Λ), x.Over n m → E'.val ι' (Edge.map hπ j x) y.2 = r (E.val ι x (y.2.comp π)) := by
    filter_upwards [t.eventually (MeasureScalarRules.of_near ((E.eventually_conv hι n).and (E.eventually_conv (hι'.comp j) n))),
      MeasureScalarRules.of_near (E.val_map_uniform hι' hπ j n)] with y ⟨k, k'⟩ v m x ⟨q, hx⟩
    refine (v m x ⟨q, hx⟩).trans (((k.hasSum hx).map r r.continuous).unique ((k'.hasSum hx).congr_fun fun i => ?_)).symm
    exact (map_smul r _ _).trans (congrArg _ (re _ _))
  obtain ⟨n, o⟩ := a.isOver
  refine ⟨⟨a.unit.map _, ?_, ?_⟩, fun m hm U x y ε z => ?_, fun m hm ρ l => ?_, map_mul (Edge.map hπ j) .. ▸ Edge.isOver_map j hπ h.isOver, ?_⟩
  · obtain ⟨m, k⟩ := Edge.over_map j hπ
    simp only [← map_vec hπ e j hj hf, ← map_mul]
    exact ⟨m * (n + 1), fun α => (k _ _ _ (o α)).mono le_rfl (Nat.mul_le_mul_left _ n.le_succ)⟩
  · filter_upwards [t.eventually a.value, v n, ht] with y a v ht
    refine ⟨a.1.map r, fun α => ?_⟩
    rw [← map_vec hπ e j hj hf, ← map_mul, v _ _ (o α), Function.comp_apply, ← map_mul, ← a.2, ← ht]
    simp only [Function.comp_def, hr]
  · have := (h.hol m hm).affine 1 π
    simp only [one_mul] at this
    obtain ⟨δ, δ0, H⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 (r.continuous.tendsto' 0 0 (map_zero r)) ε z
    obtain ⟨q, hq⟩ := this U (fun _ i => hy (x i)) y δ δ0
    refine ⟨q.mapRange r (map_zero r), fun χ i => ?_⟩
    rw [Chars.poly, Finsupp.sum_mapRange_index fun _ => smul_zero _]
    simp only [← map_smul, ← map_finsuppSum, ← map_sub]
    exact mem_closedBall_zero_iff.1 (H _ (mem_closedBall_zero_iff.2 (hq χ i)))
  · obtain ⟨M, H⟩ := h.bdd m hm ρ l
    let L : A →L[ℂ_[p]] A' := ⟨r.toLinearMap.restrictScalars _, r.continuous⟩
    exact ⟨_, fun χ i => L.le_opNorm_of_le (H _ ⟨hy i.1, fun d k => i.2 _ (hπ.mem d k)⟩)⟩
  · obtain ⟨n, m, o⟩ := h.isOver
    filter_upwards [t.eventually h.value, v n] with y a v
    rw [← map_mul (Edge.map hπ j), v _ _ o, a, map_mul, map_mul, map_pow, re, hι'.ev_push (p := p), ev_mapCoeff]; rfl

end ArtinAllFields.EF.An.ContinuationRules
