import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.FrameSymbols
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Colours

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Start Coefficients CategoryTheory Filter TensorProduct Variety Covering GrMod LeafTransversalData

variable {k : Type} [Field k] [PerfectField k] {X : Variety k} [X.Projective] [X.Integral] {p : ℕ} [Fact p.Prime] [CharP k p] {D : ℕ → Type}
  [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] {Γ : Type} [Group Γ] {C : X.Covering Γ} (sm : X.SmoothAlong C.I)
  {T : C.Piece} {J : Ideal X.A} [X.Homog J] {N : X.Mod}

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {E : C.Operands 𝒞} {c c' : X.Form} {d : X.G}
  {ι : ℕ → k →+* k} {w : ℕ → ℝ} {D₀ : LenCat k} {F : Fld p} (S : ∀ e, Framed E c c' d (ι e) (w e) D₀ F)
  {L : Levels (.id X) E.letters.U ((c * c').deg - E.letters.deg) p D} {A : Coefficients L fun e => (S e).R} (hA : ∀ e, A.op e = (S e).op)
  (hc : (c * c').val ∉ X.torsion X.A)

omit [PerfectField k] [Fact p.Prime] [CharP k p] in
include hA in
theorem obeyed (z : C.Z.Nonempty) : E.LevelsSatisfyRelations L := by
  obtain ⟨n, kill⟩ := exists_pow_smul_eq_bot (IsNoetherian.noetherian (X.torsion X.A)) le_rfl
  obtain ⟨t, deep, ht⟩ := exists_deep_form X.generic n
  refine ⟨t, X.generic_ideal ▸ ht, fun e G h => ?_⟩
  obtain ⟨Φ, eq⟩ := exists_algHom ((S e).op.liftBaseChange X.A)
  have poly (G) : (L.level e).poly G = A.π e (Φ G) := poly_induction G
    (fun a => by rw [← Algebra.algebraMap_eq_smul_one, Φ.commutes, Level.poly_algebraMap, A.root_eq])
    (fun v G h => by rw [map_mul, map_mul, map_mul, h, Level.poly_letter, A.word_eq, hA, eq]) fun _ _ a b => by simp only [map_add, a, b]
  have : Φ G ∈ _ := (toGerms_eq_zero z).1 <| Letters.map_rel h (noTorsion_germs C _) (C.toGerms ∘ₗ Φ.toLinearMap) fun v F G z => by
    change C.toGerms (Φ _) = 0
    rw [map_mul Φ, map_mul Φ, toGerms_mul, toGerms_mul, eq, ← (S e).σ_q, z, map_zero, zero_mul, mul_zero]
  rw [poly, map_smul, (Submodule.bot_smul ⊤).le (smul_mem_smul_top (J' := ⊥) (fun _ m => kill.le (Submodule.smul_mem_smul deep m)) this), map_zero]

variable (ob : E.LevelsSatisfyRelations L)

section

variable (V : A.OnPiece T J N) (base : X.zeros J ⊆ T.base) {B : 𝒞} {ε : Module.End X.A N}

include sm base hc in
theorem exists_frames : ∃ (t t' : X.Form) (φ φ' : V.S) (f g : _), V.Acts 0 t φ f ∧ V.Acts 0 t' φ' g ∧ f * g = 1 ∧ g * f = 1 ∧
    ∀ B u, A.Frac 0 1 (fun e => 1 ⊗ₜ (S e).col B) u → V.Acts 0 c' (V.q (framed (S · |>.toStandard) B)) (g * V.Ψ u * f) := by
  have ne : c'.val ∉ X.torsion X.A := fun h => hc (Ideal.mul_mem_left _ _ h)
  obtain ⟨a, b, -, ga, -, gb, rfl⟩ := X.exists_ample.choose_spec.exists_sub d
  obtain ⟨x, hx, nx⟩ := ga X.generic
  obtain ⟨y, hy, ny⟩ := gb X.generic
  rw [X.generic_ideal] at nx ny
  obtain ⟨f, hf⟩ := V.exists_acts sm base (t := ⟨a, x, hx⟩) nx (φ := y • fun e => (S e).frame) fun e => smul_mem_formal hy (S e).frame_mem
  obtain ⟨g, hg⟩ := V.exists_acts sm base (mul_ne (t := ⟨b, y, hy⟩) ne ny) (φ := x • fun e => (S e).coord) fun e =>
    smul_mem_formal hx (S e).coord_mem (by simp; abel)
  rw [map_smul] at hf hg
  have one {φ ψ : ∀ e, C.Germs (X.A ⊗[k] (S e).R)} (h : ∀ e, φ e * ψ e = c'.val • 1) : V.q φ * V.q ψ = c'.val • 1 := by
    rw [← map_mul, ← map_one V.q, ← map_smul]; exact congrArg V.q (funext h)
  refine ⟨_, _, _, _, f, g, hf, hg, (hf.mul hg (add_zero 0) rfl).eq (.one ne) ?_, (hg.mul hf (add_zero 0) rfl).eq (.one ne) ?_, fun B u h => ?_⟩
  · rw [smul_mul_smul_comm, one fun e => (S e).frame_coord]; simp only [Form.val_mul]; module
  · rw [smul_mul_smul_comm, one fun e => (S e).coord_frame]; simp only [Form.val_mul]; module
  obtain ⟨ε, hε⟩ := V.exists_acts sm base ne (φ := framed (S · |>.toStandard) B) fun e =>
    mul_mem_formal (mul_mem_formal (S e).coord_mem (toGerms_mem (M := X.const _) (tmul_mem_constDeg X.one_mem _)) rfl) (S e).frame_mem
  rwa [((hg.mul (V.acts h) (add_zero 0) rfl).mul hf (add_zero 0) rfl).eq hε]
  rw [smul_mul_assoc, smul_mul_smul_comm, ← V.q_toGerms, ← map_mul, ← map_mul]
  change _ • _ • V.q (framed (S · |>.toStandard) B) = _
  simp only [Form.val_mul, Form.val_one]; module

include hA base in
theorem action_colour (h : V.Acts 0 c' (V.q (framed (S · |>.toStandard) B)) ε) {s : X.A} {z}
    (r : s • (E.operators p sm hc).colour B - C.toGerms z ∈ C.vanish _ T J) : V.Ψ ((E.act L ob).ρ z) = s • ε := LinearMap.ext fun m => V.saturated.eq fun y _ => by
  obtain ⟨t, v, z', ht, ⟨mem, fr⟩, rep, r'⟩ := E.exists_colour p sm hc base B y
  have a := V.acts (A.frac_action (v := fun e => (A.op e).liftBaseChange X.A (v e)) fr (fun e => constDeg_induction (mem e)
    (fun x hx u => (X.const _).smul_mem' hx (A.op_mem e u)) fun _ _ a b => by rw [map_add]; exact add_mem a b) fun e => by rw [Level.poly_letter, A.word_eq])
  rw [V.eq (x := t.val) (φ := c.val • framed (S · |>.toStandard) B) (.of_forall fun e => by
    have := bind_mem_vanish (S e).σ (rep e)
    rwa [map_sub, map_smul, (S e).σ_e, bind_toGerms, (S e).σ_q, ← hA] at this), map_smul, mul_smul_comm] at a
  have : t.val • V.Ψ ((E.act L ob).ρ z) m = s • V.Ψ ((E.act L ob).ρ ((E.alg (c * c') p).q z')) m :=
    rep_agree base V.saturated (.applyₗ m ∘ₗ (V.Ψ.comp (E.act L ob).toAlgHom).toLinearMap) (fun a h z => congr($(V.kill a h) _)) r r'
  rw [E.act_q, a.eq (h.smul t) (by rw [smul_smul, mul_comm c'.val]; rfl)] at this
  exact ⟨t, ht, this.trans (smul_comm ..)⟩

end

include hA in
theorem exists_conjugate [(L.sheaf 0).RegularNear C.Z] (V : C.Compact) : ∃ i : (L.sheaf 0).sec V.V ≅ (L.sheaf 0).sec V.V,
    ∀ B (u : L.sheaf 0 ⟶ L.sheaf 0), A.Frac 0 1 (fun e => 1 ⊗ₜ (S e).col B) u.el.hom →
      (E.operators p sm hc).ActsAs (E.act L ob) V B (i.hom ≫ u.sec V.V ≫ i.inv).el.hom ∧
        ∀ x, Commute ((L.sheaf 0).secEnd V.V ((E.act L ob).ρ x)) (i.hom ≫ u.sec V.V ≫ i.inv).el.hom := by
  have base := supp_eq_zeros.ge.trans V.supp_le
  obtain ⟨P, e⟩ := A.exists_onPiece sm base (((L.sheaf 0).tensor V.V).saturated .univ) (fun a h => sec_ext fun v m => by
    rw [LinearMap.smul_apply, ← map_smul, ← map_smul, smul_tmul', Module.mem_annihilator.1 h, zero_tmul, map_zero]; rfl) ((L.sheaf 0).secEnd V.V)
  obtain ⟨t, t', φ, φ', f, g, hf, hg, fg, gf, H⟩ := exists_frames sm S hc P base
  have el {t φ f} (h : P.Acts 0 t φ f) : ∃ u : (L.sheaf 0).sec V.V ⟶ _, u.el.hom = f :=
    (exists_hom_elements_eq ⟨f, h.mem_deg fun l u z => e ▸ secEnd_mem _ _ z⟩ fun r m => by
      have := h.commute_op r
      rw [e, secEnd_op] at this
      exact LinearMap.congr_fun this m).imp fun _ e => by rw [e]
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := el hf, el hg
  refine ⟨⟨f, g, hom_ext_el fun m => ?_, hom_ext_el fun m => ?_⟩, fun B u h => ?_⟩
  · simp only [Hom.el, modMap_comp, modMap_id]; exact LinearMap.congr_fun gf m
  · simp only [Hom.el, modMap_comp, modMap_id]; exact LinearMap.congr_fun fg m
  replace h : P.Acts 0 c' (P.q (framed (S · |>.toStandard) B)) (f ≫ u.sec V.V ≫ g).el.hom := by
    convert H B _ h using 1
    rw [e, secEnd_elements]; simp only [Hom.el, modMap_comp]; rfl
  exact ⟨fun s z r => e ▸ action_colour sm S hA hc ob P base h r, (E.alg (c * c') p).onto.forall.2 fun x => by
    rw [E.act_q, ← e]; exact OnPiece.commute (S · |>.toStandard) hA P h x⟩

end ArthurParameters.Nef
