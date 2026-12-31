import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.FunctionLaurent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Eigenconditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.ValueLaws
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Matrix ArtinGalois.Z Coord
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p} [B.Over L.toSubgroup]
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {ν : Ch L}

theorem Coef.exists_eq_integersInComplexPadic {O : Subring ℂ_[p]} (h : IsO O) : ∃ C : Coef p, O = C.IntegersInComplexPadic := by
  obtain ⟨E, _, h⟩ := h
  let j := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  have le : E ≤ j.fieldRange := fun x m => Eigen.pt_mem (k := PadicAlgCl p) (O := ℚ_[p]) E.val.toRingHom (fun o => ⟨_, j.commutes o⟩) ⟨x, m⟩
  have := (((E.comap j).equivMap j).trans (IntermediateField.equivOfEq (IntermediateField.map_comap_eq_self le))).symm.toLinearEquiv.finiteDimensional
  refine ⟨⟨E.comap j⟩, Subring.ext fun x => ?_⟩
  rw [h, mem_integersInComplexPadic]
  refine ⟨fun ⟨m, l⟩ => ?_, fun ⟨a, l, e⟩ => e ▸ ⟨a.2, (IsClosedDiscreteValuationRing.norm_em a).trans_le l⟩⟩
  obtain ⟨a, rfl⟩ := le m
  exact ⟨⟨a, m⟩, (IsClosedDiscreteValuationRing.norm_em _).ge.trans l, rfl⟩

theorem Values.BoundaryOperatorLaws.spectral {bnd s} (op : V.BoundaryOperatorLaws bnd s ν S) (hW : ∀ g, (ν g : ℂ_[p]) ∈ Z.WittSubring p) (u : Z.UnrOut S ν) {st : Stage B ν S}
    (big : st.Big bnd) (rich : st.HasEnoughTwists W) (κ : Coord (edge B L S)) (small : ∀ x ∈ st.N, x ∈ κ.U) :
    ∃ f, Spectral B.toZ W.weights st.G st.T f ∧ ∀ π (C : Coef p) (Θ : (edge B L S).𝔸 C.Br), Θ.IsOver →
      (edge B L S).Far (st.Takes V s π Θ) → f π = κ.fn C Θ := by
  let E := edge B L S
  let l : Filter (ℕ × Chars (Cl L.toSubgroup S) ℂ_[p]) := (E.far ℂ_[p]).map (fun x => (x.1, E.θ V.z x.1 * x.2)) ⊓ 𝓟 {x | st.Adm W s x.2}
  have hl {P : _ → Prop} : (∀ᶠ x in l, P x) ↔ E.Far fun n δ => st.Adm W s (E.θ V.z n * δ) → P (n, E.θ V.z n * δ) := eventually_inf_principal
  clear_value l
  have uniq {f f' c c'} (h : κ.Rep f c) (k : κ.Rep f' c') (e : ∀ᶠ x in l, f x.2 = f' x.2) : c = c' := by
    obtain ⟨δ, r⟩ := rich s
    refine h.unique k (fun g m => ⟨small g m, st.ell_N g m⟩) V.z (δ := δ) (by simpa using (r 1 .one fun _ _ => rfl).1) fun ξ a b =>
      ((hl.1 e).frequently (δ * ξ)).mono fun n e => e.2 ?_
    have := (inferInstance : IsFiniteZpModule p (Cl L.toSubgroup S)).3
    rw [mul_left_comm]
    exact r _ ((E.isOfFinOrder_θ _ n).mul a) fun g m => show E.θ V.z n g * ξ g = 1 by rw [b g m, E.θ_eq_one _ _ (st.ell_N g m), one_mul]
  obtain ⟨f, hf⟩ : ∃ f : Z.Form → ℂ_[p], ∀ {π g c}, κ.Rep g c → (∀ᶠ x in l, g x.2 = st.target V s π x.1 x.2) → f π = c := by
    let P π c := ∃ g, κ.Rep g c ∧ ∀ᶠ x in l, g x.2 = st.target V s π x.1 x.2
    refine ⟨fun π => Classical.epsilon (P π), fun {π g c} r e => ?_⟩
    obtain ⟨g', r', e'⟩ := Classical.epsilon_spec (p := P π) ⟨c, g, r, e⟩
    exact uniq r' r (EventuallyEq.trans e' (.symm e))
  refine ⟨f, fun G D h1 h2 h3 => ?_, fun π C Θ o k => hf (κ.rep o) (hl.2 (k.mono fun _ _ _ h => h V.z))⟩
  obtain ⟨C, hC⟩ := Coef.exists_eq_integersInComplexPadic G.isO
  have algO (o : G.O) : o.1 ∈ alg p := let ⟨a, _, e⟩ := hC.le o.2; ⟨a, e⟩
  obtain ⟨e, v, mem, rep, act⟩ : ∃ (e : D.GradedEndomorphismCoordinates ℂ_[p]) (v : _ → D.GradedEndomorphismCoordinates ℂ_[p]), (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧
      (∀ i a a' β, κ.Rep (v · i a a' β) (e i a a' β)) ∧
      ∀ᶠ x in l, D.Chain (.id _) (v x.2) ∧ ∀ y π, D.OccursInComplex (.id _) y π → D.Acts (.id _) (v x.2) y π (st.target V s π x.1 x.2) := by
    obtain ⟨Z, o, k⟩ := op hW u st G D C big h1 h2 h3 hC
    have : C.Br = WittExtendedSubring G.O := by rw [hC, C.unramifiedCompositumRing_eq_sup]; rfl
    exact ⟨fun i a a' β => κ.fn C (Z i a a' β), fun χ i a a' β => E.val C.Br.subtype (Z i a a' β) χ, fun _ _ _ _ => this.le (Subtype.prop _),
      fun i a a' β => κ.rep (o i a a' β), hl.2 (k.mono fun _ _ _ h => h V.z)⟩
  refine ⟨e, mem, (Eigen.chain_iff D e).2 fun i a a' γ => ?_, fun y π occ => ?_⟩
  · exact uniq (.sum fun c => .sum fun β => (rep i c a' β).mul_const (algO _)) (.sum fun c => .sum fun β => (rep _ a c β).mul_const (algO _))
      (act.mono fun x h => (Eigen.chain_iff D _).1 h.1 i a a' γ)
  have := Module.Finite.of_basis D.b
  have hy := Eigen.pt_mem (k := PadicAlgCl p) (O := G.O) y fun o => occ.1 o ▸ algO o
  have test := Eigen.test (Eigen.lam_eig D hy (fun z => ((IsIso.out (B := B) _).1 ⟨z, rfl⟩).imp fun _ e => e.symm) π)
    fun l => Eigen.lam_bd D.C hy l (q := G.q)
  have key (w x) (m : x ∈ D.E (.id _) y π) (hw : ∀ a, w a ∈ alg p) (hx : ∀ a, x a ∈ alg p) (z : ∀ b ∈ D.C.Bd y G.q, w ⬝ᵥ b = 0) :
      ∃ g, κ.Rep g (w ⬝ᵥ D.push e y G.q *ᵥ x) ∧ ∀ᶠ i in l, g i.2 = st.target V s π i.1 i.2 * (w ⬝ᵥ x) := by
    refine ⟨fun χ => w ⬝ᵥ D.push (v χ) y G.q *ᵥ x, ?_, act.mono fun i h => ?_⟩
    · have := Rep.sum (s := .univ) fun a => Rep.mul (hw a) <| Rep.sum (s := .univ) fun a' => Rep.mul_const (hx a') <|
        Rep.sum (s := .univ) fun β => (rep G.q a a' β).mul_const (hy (D.b β))
      simpa only [dotProduct, mulVec, Lev.push, of_apply, smul_eq_mul] using this
    · simpa [sub_eq_zero] using z _ (h.2 y π occ x m)
  obtain ⟨g, c, r, k⟩ : ∃ g c, κ.Rep g c ∧ ∀ᶠ i in l, g i.2 = st.target V s π i.1 i.2 := by
    obtain ⟨x, m, ne⟩ := occ.2.2
    by_contra no
    refine ne (one_mulVec x ▸ test 1 (fun w x m hw hx z => ?_) m)
    rw [one_mulVec]
    by_contra ne
    obtain ⟨g, r, k⟩ := key w x m hw hx z
    exact no ⟨_, _, r.mul_const (a := (w ⬝ᵥ x)⁻¹) (inv_mem (sum_mem fun a _ => mul_mem (hw a) (hx a))),
      k.mono fun i h => by rw [h, mul_inv_cancel_right₀ ne]⟩
  intro x m
  have t (x) : (D.push e y G.q - c • 1) *ᵥ x = D.push e y G.q *ᵥ x - c • x := by rw [sub_mulVec, smul_mulVec, one_mulVec]
  rw [hf r k, ← t]
  refine test _ (fun w x m hw hx z => ?_) m
  obtain ⟨g', r', k'⟩ := key w x m hw hx z
  rw [t, dotProduct_sub, dotProduct_smul, sub_eq_zero]
  exact uniq r' (r.mul_const (a := w ⬝ᵥ x) (sum_mem fun a _ => mul_mem (hw a) (hx a))) ((k.and k').mono fun _ h => by rw [h.1, h.2])

end ArtinSoluble.L.Fam
