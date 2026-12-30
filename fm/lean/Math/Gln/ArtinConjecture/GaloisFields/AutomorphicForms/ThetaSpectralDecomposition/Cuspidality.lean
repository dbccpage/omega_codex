import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.SatakeSums
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sp

section cpt
variable {k : Fld} [NumberField k] {N : ℕ}

theorem cpt_apply (v : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (i j : Fin N) : (cpt v u).val i j = (u.val i j).2 v := rfl

theorem cpt_jFin (w v : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) :
    (cpt v (RamanujanSelberg.finitePlaceEmbedding w x)).val = if h : v = w then h ▸ x.val else 1 := by
  refine Matrix.ext fun i j => ?_
  rw [cpt_apply]
  simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.one_apply]
  have hR : ∀ p q : RamanujanSelberg.Ad k, (p + q).2 = p.2 + q.2 := fun p q => rfl
  rw [hR]
  by_cases h : v = w
  · subst h
    rw [dif_pos rfl]
    change ((if i = j then (1 : RamanujanSelberg.Ad k) else 0).2 v) + (RestrictedProduct.single (fun w => w.adicCompletionIntegers k) v _) v = _
    rw [RestrictedProduct.single_eq_same]
    split_ifs
    · change (1 : v.adicCompletion k) + (_ - 1) = _
      ring
    · change (0 : v.adicCompletion k) + (_ - 0) = _
      ring
  · rw [dif_neg h, Matrix.one_apply]
    split_ifs
    · change (1 : v.adicCompletion k) + (RestrictedProduct.single (fun w => w.adicCompletionIntegers k) w
        (x.val i j - 1)) v = 1
      rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
    · change (0 : v.adicCompletion k) + (RestrictedProduct.single (fun w => w.adicCompletionIntegers k) w
        (x.val i j - 0)) v = 0
      rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
end cpt

theorem theta_lev {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (i : Fam Tw) (Lv : ℕ)
    (hlev : ∀ s, g.InAdelicSymmetricSpace s → Lev Lv fun x => S.Φf i 0 (g.act s x)) (u : RamanujanSelberg.G k (2 * n + 1)) (hu1 : Fin1 u)
    (hu : ∀ v, cpt v u ∈ RamanujanSelberg.KO v _ ∧ ∀ a b, Valued.v (((cpt v u).val - 1) a b) ≤ Valued.v (Lv : v.adicCompletion k))
    (y : RamanujanSelberg.G k (2 * n + 1)) : g.θ (S.Φ i 0) (y * u) = g.θ (S.Φ i 0) y := by
  unfold GlobalChoices.θ
  refine tsum_congr fun s => ?_
  show S.Φa _ * S.Φf i 0 _ = S.Φa _ * S.Φf i 0 _
  rw [apply_act_mul_eq_of_Arch_of_Fin1 thR g _ _ S.arch _ _ _ hu1]
  congr 1
  exact hlev _ s.out.2 u hu1 hu y

theorem stab_open {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (t : RamanujanSelberg.G k (2 * n + 1)) (ht : TOk S t) (i : Fam Tw)
    (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.S) :
    IsOpen {x : GL (Fin (2 * n + 1)) (w.adicCompletion k) |
      ∀ y, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)} := by
  obtain ⟨C, hC⟩ := S.size
  obtain ⟨Lv, -, hSz⟩ := hC i 0 (fun p hp => absurd hp (Finset.notMem_empty p))
  have hLv : (Lv : w.adicCompletion k) ≠ 0 := by exact_mod_cast hSz.pos.ne'
  let H : Subgroup (GL (Fin (2 * n + 1)) (w.adicCompletion k)) :=
    { carrier := {x | ∀ y, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)}
      one_mem' := fun y => by simp
      mul_mem' := fun {x x'} hx hx' y => by
        show g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w (x * x') * t⁻¹) = _
        rw [map_mul, ← mul_assoc, hx' (y * RamanujanSelberg.finitePlaceEmbedding w x), hx y]
      inv_mem' := fun {x} hx y => by
        show g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x⁻¹ * t⁻¹) = _
        have := hx (y * RamanujanSelberg.finitePlaceEmbedding w x⁻¹)
        rw [mul_assoc y, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  let U : Set (GL (Fin (2 * n + 1)) (w.adicCompletion k)) :=
    {x | x ∈ RamanujanSelberg.KO w _ ∧ ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖(Lv : w.adicCompletion k)‖}
  have hKO : IsOpen ((RamanujanSelberg.KO w (2 * n + 1) : Subgroup _) : Set (GL (Fin (2 * n + 1)) (w.adicCompletion k))) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (K := k) (v := w) (n := 2 * n + 1)]; exact SymplecticTransfer.integralGLSubgroup_open
  have hUo : IsOpen U := by
    have hU : U = ((RamanujanSelberg.KO w (2 * n + 1) : Subgroup _) : Set (GL (Fin (2 * n + 1)) (w.adicCompletion k))) ∩
        ⋂ a, ⋂ b, {x | ‖(x.val - 1) a b‖ ≤ ‖(Lv : w.adicCompletion k)‖} := by
      ext x; simp [U, Set.mem_iInter]
    rw [hU]
    refine hKO.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
    have hc : Continuous fun x : GL (Fin (2 * n + 1)) (w.adicCompletion k) => (x.val - 1) a b :=
      (((Units.continuous_val (M := Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k))).sub
        continuous_const).matrix_elem a b)
    have := (IsUltrametricDist.isOpen_closedBall (0 : w.adicCompletion k) (norm_ne_zero_iff.2 hLv)).preimage hc
    convert this using 1
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]
  have h1U : (1 : GL (Fin (2 * n + 1)) (w.adicCompletion k)) ∈ U := ⟨one_mem _, fun a b => by simp⟩
  have hUH : U ⊆ H := by
    intro x hx y
    have hu1 : Fin1 (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) := by
      rw [fin1_iff, map_mul, map_mul, map_inv, (fin1_iff _).1 ht.2.1, (fin1_iff _).1 (fin1_jFin w x)]
      simp
    rw [show y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹ = y * t⁻¹ * (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) by group]
    refine theta_lev S i Lv hSz.lev _ hu1 (fun v => ?_) _
    have hcv : cpt v (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = cpt v t * cpt v (RamanujanSelberg.finitePlaceEmbedding w x) * (cpt v t)⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    by_cases hv : v = w
    · subst hv
      have e : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x := Units.ext (by rw [cpt_jFin, dif_pos rfl])
      rw [hcv, ht.1 v hw, e, one_mul, inv_one, mul_one]
      exact ⟨hx.1, fun a b => (Valued.toNormedField.norm_le_iff).1 (hx.2 a b)⟩
    · have e : cpt v (RamanujanSelberg.finitePlaceEmbedding w x) = 1 := Units.ext (by rw [cpt_jFin, dif_neg hv]; rfl)
      rw [hcv, e, mul_one, mul_inv_cancel]
      exact ⟨one_mem _, fun a b => by simp⟩
  exact Subgroup.isOpen_of_mem_nhds H (g := 1) (Filter.mem_of_superset (hUo.mem_nhds h1U) hUH)

theorem adelicScalar_comm_cusp {k : Fld} [NumberField k] {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) :
    RamanujanSelberg.blockScalarDiagonal N z * x = x * RamanujanSelberg.blockScalarDiagonal N z := by
  have e : (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val = Matrix.diagonal fun _ => (z : RamanujanSelberg.Ad k) := by
    show Matrix.diagonal (fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) = _
    congr 1
    funext a
    exact if_pos a.isLt
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem theta_cen {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (i : Fam Tw) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ)
    (hω : ∀ s z, g.InAdelicSymmetricSpace s → S.Φ i 0 (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω z * S.Φ i 0 s)
    (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k (2 * n + 1)) :
    g.θ (S.Φ i 0) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = ω z * g.θ (S.Φ i 0) x := by
  unfold GlobalChoices.θ
  rw [← tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [adelicScalar_comm_cusp, ← act_act, hω _ _ (act_mem_symmetricSpace₃ inv g _ _ s.out.2)]

section inv
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem adelicScalar_mul₂ (a b : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N (a * b) : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N a * RamanujanSelberg.blockScalarDiagonal N b := by
  refine Units.ext ?_
  show Matrix.diagonal (fun i : Fin N => if i.val < N then ((a * b : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) else 1) =
    Matrix.diagonal (fun i : Fin N => if i.val < N then (a : RamanujanSelberg.Ad k) else 1) *
      Matrix.diagonal (fun i : Fin N => if i.val < N then (b : RamanujanSelberg.Ad k) else 1)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem adelicScalar_one₃ : (RamanujanSelberg.blockScalarDiagonal N (1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.G k N) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal (fun i : Fin N => if i.val < N then ((1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) else 1) = 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

theorem bar_alg (γ : GL (Fin N) k) : g.bar (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) =
    Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))
      (Matrix.GeneralLinearGroup.map (IsCMField.complexConj k : k →+* k) γ) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  exact g.hc.2 (γ.val a b)

theorem act_mem (γ : GL (Fin N) k) (s : RationalGeneralLinear k N) :
    g.act s.1 (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) ∈ RationalGeneralLinear k N := by
  unfold GlobalChoices.act
  rw [bar_alg]
  exact mul_mem (mul_mem (inv_mem ⟨γ, rfl⟩) s.2) ⟨_, rfl⟩

def twistedConjSymmetricSpace (γ : GL (Fin N) k) (s : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
  ⟨⟨_, act_mem g γ s.1⟩, act_mem_symmetricSpace₃ inv g _ _ s.2⟩

theorem twistedConjSymmetricSpace_scalar_rel (γ : GL (Fin N) k) (s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1})
    (h : ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1) :
    ∃ z : kˣ, (twistedConjSymmetricSpace g γ s').1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * (twistedConjSymmetricSpace g γ s).1.1 := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  show g.act s'.1.1 _ = _ * g.act s.1.1 _
  unfold GlobalChoices.act
  rw [hz, ← mul_assoc, ← adelicScalar_comm_cusp]
  group

theorem twistedConjSymmetricSpace_inv_apply (γ : GL (Fin N) k) (s : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : twistedConjSymmetricSpace g γ⁻¹ (twistedConjSymmetricSpace g γ s) = s := by
  refine Subtype.ext (Subtype.ext ?_)
  show g.act (g.act s.1.1 _) _ = s.1.1
  rw [act_act, ← map_mul, mul_inv_cancel, map_one]
  unfold GlobalChoices.act GlobalChoices.bar
  simp

def eS (γ : GL (Fin N) k) : g.RationalSymmetricSpaceModCenter N ≃ g.RationalSymmetricSpaceModCenter N where
  toFun := Quot.map (twistedConjSymmetricSpace g γ) (twistedConjSymmetricSpace_scalar_rel g γ)
  invFun := Quot.map (twistedConjSymmetricSpace g γ⁻¹) (twistedConjSymmetricSpace_scalar_rel g γ⁻¹)
  left_inv q := by
    induction q using Quot.ind with
    | mk s => exact congrArg (Quot.mk _) (twistedConjSymmetricSpace_inv_apply g γ s)
  right_inv q := by
    induction q using Quot.ind with
    | mk s =>
      have := twistedConjSymmetricSpace_inv_apply g γ⁻¹ s
      rw [inv_inv] at this
      exact congrArg (Quot.mk _) this

theorem rel_of_eqv {a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}}
    (h : Relation.EqvGen (fun s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} =>
      ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1) a b) :
    ∃ z : kˣ, b.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a.1.1 := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨1, by rw [map_one, adelicScalar_one₃, one_mul]⟩
  | symm x y _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z⁻¹, ?_⟩
    rw [hz, ← mul_assoc, ← adelicScalar_mul₂, ← map_mul, inv_mul_cancel, map_one, adelicScalar_one₃, one_mul]
  | trans x y w _ _ ih1 ih2 =>
    obtain ⟨z, hz⟩ := ih1
    obtain ⟨z', hz'⟩ := ih2
    refine ⟨z' * z, ?_⟩
    rw [hz', hz, ← mul_assoc, ← adelicScalar_mul₂, ← map_mul]
end inv

section inv2
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem bar_comm (D : RamanujanSelberg.G k N) (hD : ∀ x, D * x = x * D) (x : RamanujanSelberg.G k N) : g.bar D * x = x * g.bar D := by
  have h1 : g.bar (g.bar x) = x := inv k g N x
  have h2 : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  calc g.bar D * x = g.bar D * g.bar (g.bar x) := by rw [h1]
    _ = g.bar (D * g.bar x) := (h2 _ _).symm
    _ = g.bar (g.bar x * D) := by rw [hD]
    _ = x * g.bar D := by rw [h2, h1]

theorem mul_complexConj_eq_one_of_mem_symmetricSpace (hN : 0 < N) (a : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) (z : kˣ)
    (h : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a.1.1)) :
    z.val * IsCMField.complexConj k z.val = 1 := by
  set D : RamanujanSelberg.G k N := RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) with hDdef
  have hD : ∀ x, D * x = x * D := fun x => adelicScalar_comm_cusp _ x
  have h2 : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  have hDD : D * g.bar D = 1 := by
    have ha := a.2
    unfold GlobalChoices.InAdelicSymmetricSpace at h ha
    rw [h2] at h
    calc D * g.bar D = D * g.bar D * (a.1.1 * g.bar a.1.1) := by rw [ha, mul_one]
      _ = D * a.1.1 * (g.bar D * g.bar a.1.1) := by
        rw [mul_assoc D, ← mul_assoc (g.bar D), bar_comm g D hD a.1.1]; group
      _ = 1 := h
  have e00 := congrArg (fun M : RamanujanSelberg.G k N => M.val ⟨0, hN⟩ ⟨0, hN⟩) hDD
  simp only [Units.val_mul, Units.val_one, Matrix.one_apply_eq] at e00
  have hDv : D.val = Matrix.diagonal fun b : Fin N => if b.val < N then algebraMap k (RamanujanSelberg.Ad k) z.val else 1 := rfl
  rw [hDv, Matrix.diagonal_mul] at e00
  have hb : (g.bar D).val ⟨0, hN⟩ ⟨0, hN⟩ = g.c (D.val ⟨0, hN⟩ ⟨0, hN⟩) := rfl
  rw [hb, hDv, Matrix.diagonal_apply_eq, if_pos hN, g.hc.2, ← map_mul] at e00
  exact NumberField.AdeleRing.algebraMap_injective (𝓞 k) k (e00.trans (map_one _).symm)

theorem act_scalar_mul₂ (a x : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ) : g.act (RamanujanSelberg.blockScalarDiagonal N z * a) x = RamanujanSelberg.blockScalarDiagonal N z * g.act a x := by
  unfold GlobalChoices.act
  rw [← mul_assoc x⁻¹, ← adelicScalar_comm_cusp z x⁻¹]
  simp only [mul_assoc]

theorem theta_inv (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ)
    (hz : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (γ : GL (Fin N) k) (x : RamanujanSelberg.G k N) :
    g.θ Φ (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * x) = g.θ Φ x := by
  unfold GlobalChoices.θ
  conv_rhs => rw [← (eS g γ).tsum_eq]
  refine tsum_congr fun s => ?_
  have h0 : eS g γ s = Quot.mk _ (twistedConjSymmetricSpace g γ s.out) := by
    conv_lhs => rw [← Quot.out_eq s]
    rfl
  have h1 := (Quot.out_eq (eS g γ s)).trans h0
  obtain ⟨z, hz'⟩ := rel_of_eqv g (Quot.eqvGen_exact h1)
  have hn1 := mul_complexConj_eq_one_of_mem_symmetricSpace g hN (eS g γ s).out z (hz' ▸ (twistedConjSymmetricSpace g γ s.out).2)
  rw [← act_act]
  change Φ (g.act (twistedConjSymmetricSpace g γ s.out).1.1 x) = _
  rw [hz', act_scalar_mul₂, hz _ z (act_mem_symmetricSpace₃ inv g _ _ (eS g γ s).out.2) hn1]
end inv2

theorem thetaTranslateCuspidal_of (hA : ThetaCuspidalityAnalytic) (hSC : ArtinGalois.SliceCentralCharacter.SysCen) : ThetaTranslateCuspidal := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hA hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hSC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨hc, ⟨C, hC⟩, hcu, hinf⟩ := h1 κ (le_of_max_le_left hκ) Tw hN S t ht i
  obtain ⟨⟨ω, -, hω⟩, hz⟩ := h2 κ (le_of_max_le_right hκ) Tw hN S i
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => absurd hp (Finset.notMem_empty p)
  refine ⟨?_, fun w hw => stab_open S t ht i w hw, hinf⟩
  by_cases h0 : (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) = 0
  · exact Or.inl h0
  · refine Or.inr ⟨hc, fun γ y => ?_, fun z => ⟨ω z, fun y => ?_⟩, ⟨C, hC⟩, ?_, h0⟩
    · show g.θ _ (_ * y * t⁻¹) = g.θ _ (y * t⁻¹)
      rw [mul_assoc]
      exact theta_inv g (by omega) _ (fun s z hs hn1 => hz 0 s z hoff hs hn1) γ _
    · show g.θ _ (RamanujanSelberg.blockScalarDiagonal _ z * y * t⁻¹) = ω z * g.θ _ (y * t⁻¹)
      rw [mul_assoc]
      exact theta_cen S i ω (fun s z hs => hω 0 s z hoff hs) z _
    · intro r hr hr' μ _ D hD y
      exact hcu r hr hr' μ D hD y

theorem j_of (hA : ThetaCuspidalityAnalytic) : ArtinGalois.AutomorphicHeckeAnalysis.Sp.J := fun hFin hMem hC hSC hSp =>
  reducedF hC (thetaTranslateCuspidal_of hA hSC) (spectralFinitenessCM_of hFin) hMem hSC hSp

end ArtinGaloisProofs.ThetaSpectralExpansion
