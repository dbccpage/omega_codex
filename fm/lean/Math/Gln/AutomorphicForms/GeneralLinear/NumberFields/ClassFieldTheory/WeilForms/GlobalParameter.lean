import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.GlobalParameter

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Twisted.Par GeneralLinearForms.Local.LLifts

namespace WeilFormGlobalParameter
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]

theorem mem_H {F : Pre} {i : K →+* Qbar} {w : F.W} : w ∈ F.H i ↔ ∀ a, F.gal w (i a) = i a := by
  rw [Pre.H, Subgroup.mem_comap, Subgroup.mem_iInf]
  rfl

theorem exists_global [IsGalois K N] (M : Model) (R : M.Rules) (D : Datum K N) : ∃ G : Par.Global M D, Continuous fun u => (G.P u).left := by
  obtain ⟨s, hs⟩ := exists_gal (K := K) (N := N) M
  set y₀ := y M ((M.ε N).comp (algebraMap K N))
  choose ψ tψ using fun i => (M.aut (D.E i) _).1 ((R (D.E i)).1.sat _ _ (D.has i)).1
  choose ρ cρ eρ using fun i => Automorphic.isChar_iff.1 ((R (D.E i)).2.2.1.dim _ _ _ (tψ i) (D.has i)).1
  let Y : ∀ i, D.X i → M.Z := fun i x => y M ((M.ε N).comp (D.em i x))
  let k : ∀ i, D.X i → M.H K → M.H (D.E i) := fun i x u => ⟨(Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i ((s u)⁻¹ • x), (mem M ..).2 fun a => by
    rw [RingHom.comp_apply, ← hs, ← D.embeddingEquivariant, smul_inv_smul]; rfl⟩
  have k_mul : ∀ i x u v, k i x (u * v) = k i x u * k i ((s u)⁻¹ • x) v := fun i x u v => Subtype.ext <| by
    simp only [k, map_mul, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, _root_.mul_inv_rev, mul_smul]
  let P : M.H K →* D.L := .mk' (fun u => ⟨fun i x => ρ i (k i x u), s u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul i x u v)).trans (map_mul ..)) (map_mul ..)
  have lc : IsLocallyConstant s := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
    convert (isOpen M ((M.ε N).comp (τ : N →+* N)) (M.ε N)).preimage (f := fun u : M.H K => y₀ * u * y₀⁻¹) (by fun_prop) using 1
    exact Set.ext fun u => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← hs]; exact (M.ε N).injective.eq_iff.symm)
  have cl' : Continuous fun u => (P u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp <|
    Continuous.subtype_mk (Continuous.mul (by fun_prop) (lc.comp fun τ => Y i (τ⁻¹ • x)).continuous) _
  refine ⟨⟨P, y₀, Y, ψ, gal_y M _, fun i x => gal_y M _, tψ, hs, fun u i x h => ?_, fun m r cr => ?_⟩, cl'⟩
  · have e : (k i x u).1 = (Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i x := by
      simp only [k]; rw [inv_smul_eq_iff.2 (show x = s u • x from h.symm)]
    rw [← e]
    exact (eρ ..).trans (by simp only [extend, (k i x u).2, dite_true])
  · have cP : Continuous (r.comp P) := by
      convert (cr.comp cl').mul (lc.comp fun τ => r (.inr τ)).continuous using 1
      exact funext fun u => (congrArg r (SemidirectProduct.inl_left_mul_inr_right (P u)).symm).trans (map_mul ..)
    let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp cP).matrix_trace⟩
    obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨r.comp P, cP, fun _ => rfl⟩)
    exact ⟨φ, γ, tφ, fun _ => rfl⟩
end WeilFormGlobalParameter

set_option linter.unusedVariables false in
theorem s_param (h2 : St_hecke) (h4 : St_local) (h12 : St_infty) : St_param := by
  intro M P A F θ n gv T W K N _ _ _ _ _ _ D i
  have h := liftingCondition M
  obtain ⟨G, cG⟩ := WeilFormGlobalParameter.exists_global M h.rules D
  obtain ⟨yi, hy⟩ := ex M i
  let Ψ : M.H K →ₜ* F.WeilFormLGroup D i :=
    { toFun u := ⟨(G.P u, θ (yi * G.y₀ * u * (yi * G.y₀)⁻¹)), fun a => by
        rw [T.gal, ← hy, ← hy, G.right, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]
        congr 2; simp [mul_assoc]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' u v := Subtype.ext (Prod.ext (map_mul ..) (by simp [mul_assoc]))
      continuous_toFun := continuous_induced_rng.2 (cG.prodMk (show Continuous fun u : M.H K => θ (yi * G.y₀ * u * (yi * G.y₀)⁻¹) by fun_prop)) }
  have two : ∀ x g (u : (x * yi * G.y₀)⁻¹ * g * (x * yi * G.y₀) ∈ M.H K), (Ψ ⟨_, u⟩).1.2 = θ (x⁻¹ * g * x) := fun x g u =>
    congrArg θ (by simp [mul_assoc])
  refine ⟨Ψ, fun w hw => ?_, fun p e => ?_, fun e w o => ?_⟩
  · obtain ⟨z, rfl⟩ := T.onto w
    refine ⟨⟨_, (M.mem K _).2 fun a => ?_⟩, (two 1 z _).trans (by simp)⟩
    have := WeilFormGlobalParameter.mem_H.1 hw a
    rw [T.gal] at this
    rw [one_mul, map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, map_mul, AlgEquiv.mul_apply, G.hy₀, hy]
    exact this
  · obtain ⟨x, hx⟩ := ((h.rules K).2.2.2 p).1.all e
    set t := e.comp i
    have hz : M.DefinesPadicEmbedding (x * yi) t := fun a => by rw [map_mul, AlgEquiv.mul_apply, hy, hx]; rfl
    have a₀ : M.DefinesPadicEmbedding (x * yi * G.y₀) (t.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hz]; rfl
    have a : ∀ k c, M.DefinesPadicEmbedding (x * yi * G.y k c) (t.comp (D.em k c)) := fun k c a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hz]; rfl
    let J : CompletionLanglandsSubgroup (t.comp (algebraMap K N)) →* M.H K := .mk' (fun g => ⟨_, (Rules.mem a₀ g).2 g.2⟩) fun g h => Subtype.ext (by simp [mul_assoc])
    have v : ∀ g : CompletionLanglandsSubgroup (t.comp (algebraMap K N)), D.Value M.fam t g.1 (G.P (J g)) := fun g => ⟨fun b => by
        rw [← hz, ← hz, ← M.usual, ← AlgEquiv.mul_apply, ← map_mul]; exact congrArg _ (G.gal _ _ _ b),
      fun i x k h' => by
        beta_reduce
        rw [h.well _ _ _ (G.tr i), Rules.eq (a i x) (G.tr i).1.choose_spec.map_conj, map_pow]; exact G.cy _ _ _ i x k h'⟩
    refine ⟨⟨J, Continuous.subtype_mk (by fun_prop) _⟩, fun g => ⟨⟨v g, ?_⟩, fun φ γ tφ => ?_⟩⟩
    · exact two x _ _ ▸ (h4 M F θ T W.1.basic p e x hx).1 g
    · rw [h.well _ _ _ tφ, Rules.eq a₀ tφ.1.choose_spec.map_conj]
      exact dite_eq_left (J g).2
  · obtain ⟨x, hx, mt⟩ := h12 M P A F θ n gv T W.1.basic e
    unfold RealPlace.Gives at gv
    beta_reduce at gv
    have hz : e.comp i = P.b N ↑(x * yi) := RingHom.ext fun a => by rw [hx, hy]; rfl
    set z := x * yi
    have a₀ := n.comp K N (algebraMap K N) z (z * G.y₀) fun a => by rw [map_mul _ z, AlgEquiv.mul_apply, G.hy₀]
    have a := fun i x => n.comp _ N (D.em i x) z (z * G.y i x) fun a => by rw [map_mul _ z, AlgEquiv.mul_apply, G.hy]
    rw [hz] at o
    have u : (z * G.y₀)⁻¹ * P.ι w * (z * G.y₀) ∈ M.H K := by
      have e : (ac w).comp ((P.b N z).comp (algebraMap K N)) = (P.b N z).comp (algebraMap K N) := by
        unfold ac
        split_ifs with c
        exacts [o c, rfl]
      rw [a₀, ← n.act] at e
      rw [mul_assoc]
      exact QuotientGroup.eq.1 ((P.b K).injective e).symm
    have v : D.ValueInf A (P.b N z) w (G.P ⟨_, u⟩) :=
      ⟨RingHom.congr_fun ((n.comp N N ((G.P ⟨_, u⟩).right : N →+* N) z _ (G.gal z _ u)).trans (n.act ..)),
        fun i x k e => by beta_reduce; rw [a, gv _ _ _ (G.tr i), map_pow]; exact G.cy z _ u i x k e⟩
    refine ⟨⟨_, u⟩, ⟨hz ▸ v, two x _ _ ▸ mt w⟩, fun φ γ tφ => ?_⟩
    rw [hz, a₀, gv _ _ _ tφ]
    exact dite_eq_left u

end GeneralLinearForms.WeilForms
