import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.CyclotomicDirection
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.UnitMeasures
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem Base.nice_congr {u : ι → Place p} (n : C.Nice D.K χ u) (h : ∀ i, w i ∈ (u i).prime D.K) : C.Nice D.K χ w :=
  ⟨⟨n.twist, n.reg, fun i => let ⟨_, hg, e⟩ := h i; e ▸ (n.through i).smul le_rfl (.inl n.twist.isChar) hg⟩, n.good, n.anti⟩
namespace Ctx
theorem base_reg (C : Ctx D) (hw : Lines D D.K w c) : ∃ χ, C.Nice D.K χ w ∧ C.Reg D.K (χ * C.om) :=
  let ⟨P, r, t⟩ := Base.exists_regular C hw
  ⟨P.χ, ⟨⟨P.twist, by simpa [Base.ob] using r false, t⟩, P.good, P.anti⟩, r true⟩
theorem base (C : Ctx D) (hw : Lines D D.K w c) {f : ι' → ι} (hf : Function.Injective f) {c' : ι' → ι'} (hc : ∀ i, f (c' i) = c (f i))
    (sp : ∀ i, (w (f i)).Split D.K D.Kω) : ∃ χ, C.Nice D.K χ w ∧ C.Reg D.K (χ * C.om) ∧
    ∀ (H : Pair ι C.κ) (H' : Pair ι' C.κ), SkewPair c (rk D D.K) H → SkewPair c' (rk D D.K) H' →
      Spec (Sum.elim (C.P D.K C.red χ w).uncurry (C.P D.K C.red (χ * C.om) (w ∘ f)).uncurry) (Sum.elim (polys H) (polys H')) := by
  obtain ⟨u, n, hu⟩ := Base.exists_norm hw
  obtain ⟨P, r, t⟩ := Base.exists_regular C n.lines
  let _ : ∀ b, Fintype (cond b ι' ι) := Bool.rec ‹Fintype ι› ‹Fintype ι'›
  let _ : ∀ b, DecidableEq (cond b ι' ι) := Bool.rec ‹DecidableEq ι› ‹DecidableEq ι'›
  have s : ∀ i, C.φ (u (f i)) ∈ D.Kω := fun i => by
    obtain ⟨g, hg, e⟩ := hu (f i)
    rw [eq_inv_smul_iff.mpr e, C.φ_smul (hw.line _) _ (D.setting_le_conjugationFixedField (inv_mem hg))]
    exact D.conj_mem_Kω (D.K_le_F (inv_mem hg)) (sp i ⟨(C.isDeep (hw.line _)).isFrob.mem_D, Base.φ_mem C (hw.line _)⟩)
  obtain ⟨ψ, nice, reg, h⟩ := Base.ampleOn (W := fun b => cond b ι' ι) (f := fun | false => id | true => f) (c' := fun | false => c | true => c') r n
    (fun i => Base.Pt.thr (t i) nofun) (by rintro (_ | _); exacts [Function.injective_id, hf]) (by rintro (_ | _) i; exacts [rfl, hc i])
    (by rintro (_ | _) i; exacts [Base.Pt.thr (t _) nofun, Base.Pt.thr (t _) fun _ => s i])
  refine ⟨ψ, Base.nice_congr nice hu, reg, fun H H' a b => ?_⟩
  convert (h (fun | false => H | true => H') (by rintro (_ | _); exacts [a, b])).comp
    (Sum.elim (fun x : Bool × Finset ι => ⟨false, x⟩) fun x : Bool × Finset ι' => ⟨true, x⟩) using 1 <;> ext (x | x)
  · change C.red (C.A D.K ψ w _ _) = C.red (C.A D.K (ψ * 1) u x.1 x.2)
    rw [mul_one, A_congr_prime hu]
  · exact congrArg C.red (congrFun₂ (A_congr_prime fun i => hu (f i)) x.1 x.2)
  all_goals rfl
theorem base_cyc (C : Ctx D) (hw : Lines D D.K w c) (e) : ∃ (χ : C.UnitValuedFunctions) (a : Finset ι → C.O), C.Nice D.K χ w ∧
    (∀ J, C.A D.K (χ * C.cyc) w e J = C.A D.K χ w e J + (C.ζ - 1) * a J) ∧
    ∀ G : Matrix ι ι (DualNumber C.κ), (∀ i j, (G (c j) (c i)).fst = -(G i j).fst ∧ (G (c j) (c i)).snd = (G i j).snd) →
      Spec (Sum.elim (C.P D.K C.red χ w e) fun J => C.red (a J)) (Sum.elim (fun J => (pminor G J).fst) fun J => (pminor G J).snd) := by
  obtain ⟨u, n, hu⟩ := Base.exists_norm hw
  obtain ⟨P, r, t⟩ := Base.exists_regular C n.lines
  obtain ⟨ψ, a, nice, -, h1, h2⟩ := Base.exists_cyc r n (fun i => Base.Pt.thr (t i) nofun) e
  simp only [← A_congr_prime hu] at h1 h2
  exact ⟨ψ, a, Base.nice_congr nice hu, h1, fun G h => h2 G fun i j => by ext <;> simp [h i j]⟩
end Ctx
end ArtinSoluble.G
