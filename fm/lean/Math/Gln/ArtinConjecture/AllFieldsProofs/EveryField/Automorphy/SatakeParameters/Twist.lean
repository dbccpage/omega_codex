import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.TwistStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.SphericalEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open AutomorphicRepresentationsGL AutomorphicComparison

section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : AdelicSymplecticBasics.Pl F}

theorem det_eq_entry_of_forall_eq {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] (M : Matrix ι ι R) (a : ι)
    (ha : ∀ b, b = a) : M.det = M a a := by
  have : Subsingleton ι := ⟨fun b b' => (ha b).trans (ha b').symm⟩
  exact Matrix.det_eq_elem_of_subsingleton M a

theorem norm_det_borel_eq_prod {l : ∀ i, GL ((borel n).B i) (AdelicSymplecticBasics.Fv F v)} {p : GLv (Fin n) v}
    (h : (borel n).HasLeviComponent l p) : ‖p.val.det‖ = ∏ i, ‖(l i).val.det‖ := by
  have ut : (p.val).BlockTriangular id := fun a b hab => h.1 a b hab
  rw [Matrix.det_of_isUpperTriangular ut, norm_prod]
  refine Finset.prod_congr rfl fun (i : Fin (borel n).r) _ => ?_
  rw [det_eq_entry_of_forall_eq (l i).val ⟨i, rfl⟩ fun b => Subtype.ext b.2]
  exact congrArg Norm.norm (h.2 i ⟨i, rfl⟩ ⟨i, rfl⟩)

theorem S5TwistPprodCpow {ι : Type} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (c : ℂ) :
    ((∏ i ∈ s, r i : ℝ) : ℂ) ^ c = ∏ i ∈ s, (r i : ℂ) ^ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hr a) (Finset.prod_nonneg fun i _ => hr i), ih]

theorem norm_det_cpow_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AdelicSymplecticBasics.Fv F v)) (c : ℂ) :
    ((‖g.val.det‖ : ℝ) : ℂ) ^ c ≠ 0 := by
  have h0 : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (Matrix.isUnits_det_units g).ne_zero
  rw [Complex.cpow_def_of_ne_zero h0]
  exact Complex.exp_ne_zero _

theorem twist_embeds_principalSeries {ρ : Rp (GLv (Fin n) v)} {Z : Fin n → ℂ} (c : ℂ)
    (h : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace (borel n) (fun i => triv (GLv ((borel n).B i) v)) Z) ρ) :
    AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace (borel n) (fun i => triv (GLv ((borel n).B i) v)) (fun a => Z a + c)) (ρ.tw c) := by
  obtain ⟨T, inj, mem, eqv⟩ := h
  let w : GLv (Fin n) v → ℂ := fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ c
  have w0 : ∀ g, w g ≠ 0 := fun g => norm_det_cpow_ne_zero g c
  have wm : ∀ g h, w (g * h) = w g * w h := fun g h => by
    show ((‖(g * h).val.det‖ : ℝ) : ℂ) ^ c = ((‖g.val.det‖ : ℝ) : ℂ) ^ c * ((‖h.val.det‖ : ℝ) : ℂ) ^ c
    rw [Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) c
  have wK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), w k = 1 := fun k hk => by
    show ((‖k.val.det‖ : ℝ) : ℂ) ^ c = 1
    rw [SymplecticTransfer.norm_det_integralGLSubgroup hk, Complex.ofReal_one, Complex.one_cpow]
  let T' : ρ.Y →ₗ[ℂ] (GLv (Fin n) v → PiTensorProduct ℂ fun i => (triv (GLv ((borel n).B i) v)).Y) :=
    { toFun := fun y g => w g • T y g
      map_add' := fun y y' => by funext g; simp only [map_add, Pi.add_apply, smul_add]
      map_smul' := fun a y => by funext g; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
  refine ⟨T', fun (y y' : ρ.Y) e => inj (funext fun g => smul_right_injective _ (w0 g) (congrFun e g)),
    fun (y : ρ.Y) => ?_, fun g (y : ρ.Y) => ?_⟩
  · have hm := AutomorphicComparison.mem_parabolicInducedSpace.1 (mem y)
    refine AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨?_, fun l p g hq => ?_⟩
    · exact Subgroup.isOpen_mono (H₁ := AutomorphicComparison.stab (AutomorphicComparison.rtR _ _) (T y) ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
        (H₂ := AutomorphicComparison.stab (AutomorphicComparison.rtR _ _) (T' y)) (fun h hh => by
          show SymplecticTransfer.rt h (T' y) = T' y
          funext x
          show w (x * h) • T y (x * h) = w x • T y x
          rw [wm, wK h hh.2, mul_one]
          exact congrArg (w x • ·) (congrFun (show SymplecticTransfer.rt h (T y) = T y from hh.1) x))
        (hm.1.inter (SymplecticTransfer.integralGLSubgroup_open (v := v) (ι := Fin n)))
    · show w (p * g) • T y (p * g) = _ • (PiTensorProduct.map _) (w g • T y g)
      rw [hm.2 l p g hq, map_smul, smul_smul, smul_smul, wm, mul_assoc, mul_comm (w g), ← mul_assoc]
      congr 1
      congr 1
      show ((‖p.val.det‖ : ℝ) : ℂ) ^ c * _ = _
      rw [norm_det_borel_eq_prod hq, S5TwistPprodCpow _ _ (fun i => norm_nonneg _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have r0 : ((‖(l i).val.det‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 (Matrix.isUnits_det_units (l i)).ne_zero
      rw [← Complex.cpow_add _ _ r0]
      congr 1
      ring
  · funext x
    show w x • T (w g • ρ.π g y) x = w (x * g) • T y (x * g)
    rw [T.map_smul, eqv, wm, Pi.smul_apply, smul_smul]
    rfl

theorem spherical_twist {ρ : Rp (GLv (Fin n) v)} (c : ℂ) (h : ρ.Sph) : (ρ.tw c).Sph := by
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨y, y0, fun k hk => ?_⟩
  show ((‖k.val.det‖ : ℝ) : ℂ) ^ c • ρ.π k y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hk, hy k hk, Complex.ofReal_one, Complex.one_cpow, one_smul]

theorem spherical_of_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h : ρ.Sph) : ρ'.Sph := by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, y0, hy⟩ := h
  exact ⟨e y, fun h0 => y0 (e.injective (h0.trans e.map_zero.symm)), fun k hk => by rw [← he, hy k hk]⟩

theorem heckeMatrix_of_iso_twist {ρ ρ' : Rp (GLv (Fin n) v)} (g : ρ.Good) (s : ρ.Sph) (c : ℂ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw c) ρ') :
    ∃ Z : Fin n → ℂ, HeckeM ρ (fun a => (SymplecticTransfer.qv v : ℂ) ^ (-Z a)) ∧
      HeckeM ρ' (fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(Z a + c))) := by
  obtain ⟨Z, hZ, em⟩ := RankinSelbergTheory.GammaVerticalStrips.hecke_emb g s
  exact ⟨Z, hZ, spherical_of_iso e (spherical_twist c s), fun a => Z a + c,
    AutomorphicRepresentationsGL.Lc.Emb.subquotient_of_embedding (AutomorphicRepresentationsGL.Lc.emb_iso (twist_embeds_principalSeries c em) e), fun _ => rfl⟩
end

theorem s5Twist_holds : S5Twist := by
  intro E _ n π z v _ s
  have g : (π.loc v).Good := (LocalCoefficients.locF_holds _ n π v).1.1
  have e : AutomorphicRepresentationsGL.IsIsomorphicRep ((π.loc v).tw z) ((π.twAbs z).loc v) :=
    (LocalCoefficients.locF_holds _ n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds _ n π v).2.2.2.2.1 z)
  obtain ⟨Z, h1, h2⟩ := heckeMatrix_of_iso_twist g s z e
  refine ⟨h2.1, ?_⟩
  rw [AutomorphicTensorProduct.sat_of_hecke h2, AutomorphicTensorProduct.sat_of_hecke h1]
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  show (SymplecticTransfer.qv v : ℂ) ^ (-(Z a + z)) = (SymplecticTransfer.qv v : ℂ) ^ (-Z a) * (SymplecticTransfer.qv v : ℂ) ^ (-z)
  rw [neg_add, Complex.cpow_add _ _ q0]

end ArtinAllFieldsProofs.EfAuto
