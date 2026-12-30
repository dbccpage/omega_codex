import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module
theorem exists_common_eigenvector_of_commute₄ {C G V : Type} [Field C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (r : G → End C V) (c : ∀ g h, Commute (r g) (r h)) {W : Submodule C V} (n : W ≠ ⊥) (s : ∀ g, ∀ x ∈ W, r g x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ g, ∃ a : C, r g x = a • x := by
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun M : Submodule C V => M ≠ ⊥ ∧ ∀ g, ∀ x ∈ M, r g x ∈ M) W ⟨n, s⟩
  obtain ⟨x, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.1.1
  refine ⟨x, l a, b, fun g => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 m.1.1
  obtain ⟨μ, e⟩ := End.exists_eigenvalue ((r g).restrict (m.1.2 g))
  obtain ⟨v, u, v0⟩ := e.exists_hasEigenvector
  refine ⟨μ, End.mem_eigenspace_iff.1 (m.2 (y := M ⊓ (r g).eigenspace μ) ⟨fun o => v0 (Subtype.ext (o.le ⟨v.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val (End.mem_eigenspace_iff.1 u))⟩)), fun h y o => ⟨m.1.2 h y o.1,
    End.mem_eigenspace_iff.2 ?_⟩⟩ inf_le_left a).2⟩
  rw [← End.mul_apply, (c g h).eq, End.mul_apply, End.mem_eigenspace_iff.1 o.2, map_smul]
theorem auxiliaryStatement_holds₃ : SimpleOfSimpleForPthPowerGrading := by
  intro p _ C Γ V _ _ _ _ _ _ _ _ τ A pg nm si
  cases subsingleton_or_nontrivial V
  · exact eq_top_iff.2 fun f _ => Subsingleton.elim 0 f ▸ zero_mem _
  have i1 : ∀ g, τ g⁻¹ * τ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have sc : ∀ f : End C V, (∀ a ∈ A, a * f = f * a) → (∀ g, τ (g ^ p) * f = f * τ (g ^ p)) → ∃ c : C, f = c • 1 := fun f a b => by
    obtain ⟨μ, e⟩ := End.exists_eigenvalue f
    have k : ∀ u : End C V, u * f = f * u → ∀ x ∈ f.eigenspace μ, u x ∈ f.eigenspace μ := fun u o x m => End.mem_eigenspace_iff.2 (by rw [← End.mul_apply, ← o, End.mul_apply, End.mem_eigenspace_iff.1 m, map_smul])
    exact ⟨μ, LinearMap.ext fun x => End.mem_eigenspace_iff.1 (((si _ fun x m => ⟨fun u o => k u (a u o) x m, fun g => k _ (b g) x m⟩).resolve_left e).ge trivial)⟩
  have d0 : (finrank C V : C) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have z : (Subalgebra.centralizer C (A : Set (End C V))).toSubmodule ⊓ LinearMap.ker (LinearMap.trace C V) = ⊥ := by_contra fun n => by
    obtain ⟨f, ⟨f1, f2⟩, f0, e⟩ := exists_common_eigenvector_of_commute₄ (fun g => LinearMap.mulLeftRight C (τ g, τ g⁻¹)) (fun g h => LinearMap.ext fun f => by
      simp only [End.mul_apply, LinearMap.mulLeftRight_apply, ← mul_assoc, ← map_mul]; simp only [mul_assoc, ← map_mul, mul_comm]) n fun g f ⟨a, b⟩ => ⟨fun u o => by
        have := congrArg (τ g * · * τ g⁻¹) (a _ (nm g⁻¹ u o))
        simpa only [LinearMap.mulLeftRight_apply, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_assoc _ (τ g) (τ g⁻¹), mul_one] using this, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeftRight_apply, LinearMap.trace_mul_comm, ← mul_assoc, i1, one_mul]; exact b⟩
    choose ζ e using e
    replace e : ∀ g, τ g * f = ζ g • (f * τ g) := fun g => by rw [← smul_mul_assoc, ← e, LinearMap.mulLeftRight_apply, mul_assoc, i1, mul_one]
    have e1 : ∀ g (k : ℕ), τ g * f ^ k = ζ g ^ k • (f ^ k * τ g) := fun g k => by
      induction k with
      | zero => simp
      | succ k i => rw [pow_succ, ← mul_assoc, i, smul_mul_assoc, mul_assoc, e, mul_smul_comm, smul_smul, pow_succ, mul_assoc]
    have e2 : ∀ g (k j : ℕ), τ (g ^ j) * f ^ k = (ζ g ^ k) ^ j • (f ^ k * τ (g ^ j)) := fun g k j => by
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ, map_mul, mul_assoc, e1, mul_smul_comm, ← mul_assoc, i, smul_mul_assoc, smul_smul, pow_succ', mul_assoc]
    have u : IsUnit f := (LinearMap.isUnit_iff_ker_eq_bot f).2 ((si _ fun x m => ⟨fun a o => show f _ = 0 by rw [← End.mul_apply, ← f1 a o, End.mul_apply, show f x = 0 from m, map_zero], fun g => show f _ = 0 by
      rw [← End.mul_apply, show f * τ (g ^ p) = ζ (g ^ p)⁻¹ • (τ (g ^ p) * f) by
        rw [← mul_one (τ _ * f), ← i1 (g ^ p), ← mul_assoc, mul_assoc _ f, ← smul_mul_assoc, ← mul_smul_comm, ← e, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]]
      simp [show f x = 0 from m]⟩).resolve_right fun o => f0 (LinearMap.ker_eq_top.1 o))
    have st : ∀ k : ℕ, (∀ g, (ζ g ^ k) ^ p = 1) → ∃ c : C, f ^ k = c • 1 := fun k o => sc _ (pow_mem (show f ∈ Subalgebra.centralizer C (A : Set (End C V)) from f1) k) fun g => by rw [e2, o, one_smul]
    have dn : ∀ j, (∀ g, ζ g ^ p ^ j = 1) → ∀ g, ζ g = 1 := fun j => by
      induction j with
      | zero => simp
      | succ j i =>
        refine fun o => i fun g => ?_
        obtain ⟨c, q⟩ := st (p ^ j) fun g => by rw [← pow_mul, ← pow_succ, o]
        refine smul_left_injective C ((u.pow (p ^ j)).mul ((Group.isUnit g).map τ)).ne_zero ?_
        simp only [← e1, one_smul]; rw [q]; simp
    obtain ⟨j, q⟩ := pg.exists_card_eq
    obtain ⟨c, w⟩ := st 1 fun g => by
      rw [dn j fun g => smul_left_injective C f0 (by simpa [← q] using (e2 g 1 (Nat.card Γ)).symm)]; simp
    rw [pow_one] at w
    subst w
    simp [d0] at f0 f2
    exact f0 f2
  let m : Γ → Submodule A V → Submodule A V := fun g W => ⟨W.toAddSubmonoid.comap (τ g).toAddMonoidHom, fun a x o => show τ g (a.1 x) ∈ W from Set.mem_of_eq_of_mem (show τ g (a.1 x) = (τ g * a.1 * τ g⁻¹) (τ g x) by
    rw [← End.mul_apply, ← End.mul_apply, mul_assoc, i1, mul_one]) (W.smul_mem ⟨_, nm g _ a.2⟩ o)⟩
  have mm : ∀ g W, m g (m g⁻¹ W) = W := fun g W => Submodule.ext fun x => Iff.of_eq (congrArg (· ∈ W) (LinearMap.congr_fun (i1 g) x))
  let o : Γ → Submodule A V ≃o Submodule A V := fun g => Equiv.toOrderIso ⟨m g, m g⁻¹, fun W => by simpa using mm g⁻¹ W, mm g⟩ (fun _ _ l _ q => l q) fun _ _ l _ q => l q
  have : IsArtinian A V := isArtinian_of_tower C inferInstance
  have : IsSemisimpleModule A V := .of_sSup_simples_eq_top (Submodule.restrictScalars_injective C A V ((si _ fun x q => ⟨fun a n => (sSup _ : Submodule A V).smul_mem ⟨a, n⟩ q, fun g => (sSup_le fun W w => (mm (g ^ p) W).ge.trans ((o (g ^ p)).monotone
    (le_sSup (isSimpleModule_iff_isAtom.2 (((o (g ^ p)).symm.isAtom_iff W).2 (isSimpleModule_iff_isAtom.1 w))))) : sSup _ ≤ m (g ^ p) _) q⟩).resolve_left fun n => by
      obtain ⟨W, w, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A V)).resolve_left top_ne_bot
      exact w.1 (eq_bot_iff.2 fun x q => n.le (le_sSup (α := Submodule A V) (isSimpleModule_iff_isAtom.2 w) q))))
  have : Module.Finite (End A V) V := .of_restrictScalars_finite C _ _
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, e⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := V) ⟨f.toAddHom, fun u x => by
    have := z.le (show u.restrictScalars C - (LinearMap.trace C V (u.restrictScalars C) / finrank C V) • 1 ∈ _ from ⟨sub_mem (fun a n => LinearMap.ext fun y => (u.map_smul ⟨a, n⟩ y).symm) (Subalgebra.smul_mem _ (one_mem _) _), by simp [d0]⟩)
    have k := LinearMap.congr_fun (sub_eq_zero.1 this)
    exact (congrArg f (k x)).trans ((map_smul f _ _).trans (k _).symm)⟩
  exact (LinearMap.ext fun x => (DFunLike.congr_fun e x :) : a.1 = f) ▸ a.2
end ProPGrothendieck.VirtuallySolubleAction
