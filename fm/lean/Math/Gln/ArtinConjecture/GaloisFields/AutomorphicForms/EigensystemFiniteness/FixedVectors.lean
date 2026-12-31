import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Matrix
open scoped Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.B3fin
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem comm_jFin {v : RamanujanSelberg.Pl F} {h : RamanujanSelberg.G F n} (hv : RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h = 1) (x : GL (Fin n) (v.adicCompletion F)) :
    h * RamanujanSelberg.finitePlaceEmbedding v x = RamanujanSelberg.finitePlaceEmbedding v x * h := by
  have eI : ∀ (u : InfinitePlace F), GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := fun u =>
    Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjInfinitePlace_finitePlaceEmbedding v u x a b)
  have eF : ∀ u, u ≠ v → RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u n (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := fun u hu =>
    Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one v hu x a b)
  have hI : ∀ u, GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (h * RamanujanSelberg.finitePlaceEmbedding v x) =
      GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (RamanujanSelberg.finitePlaceEmbedding v x * h) := fun u => by rw [map_mul, map_mul, eI, one_mul, mul_one]
  have hF : ∀ u, RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u n (h * RamanujanSelberg.finitePlaceEmbedding v x) = RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u n (RamanujanSelberg.finitePlaceEmbedding v x * h) := fun u => by
    by_cases e : u = v
    · subst e; rw [map_mul, map_mul, hv, one_mul, mul_one]
    · rw [map_mul, map_mul, eF u e, one_mul, mul_one]
  exact Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.ad_ext'
    (fun u => congrArg (fun m : GL (Fin n) u.Completion => m.val a b) (hI u))
    (fun u => congrArg (fun m : GL (Fin n) (u.adicCompletion F) => m.val a b) (hF u)))

theorem eventually_proj_mem_integral (h : RamanujanSelberg.G F n) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h ∈ RamanujanSelberg.KO v n := by
  have : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ a b, (h.val a b).2 v ∈ v.adicCompletionIntegers F ∧
      ((h⁻¹).val a b).2 v ∈ v.adicCompletionIntegers F :=
    eventually_all.2 fun a => eventually_all.2 fun b => (h.val a b).2.2.and ((h⁻¹).val a b).2.2
  filter_upwards [this] with v hv
  refine (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun a b => ⟨(hv a b).1, ?_⟩
  rw [← map_inv]
  exact (hv a b).2

theorem sat_right {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.G F n) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v (fun g => φ (g * h)) a := by
  filter_upwards [eventually_proj_mem_integral h] with v hv a ha
  have hc : ∀ x, h * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h))⁻¹ * RamanujanSelberg.finitePlaceEmbedding v x =
      RamanujanSelberg.finitePlaceEmbedding v x * (h * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h))⁻¹) := comm_jFin (by rw [map_mul, map_inv, RamanujanSelberg.HeckeSumCosetOrbit.P_j, mul_inv_cancel])
  generalize hh : h * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h))⁻¹ = h' at hc
  have e : (fun g => φ (g * h)) = fun g => φ (g * h') := funext fun g => by
    rw [← ha.2.1 _ hv (g * h'), ← hh, mul_assoc, inv_mul_cancel_right]
  rw [e]
  refine ⟨ha.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ _ = φ _
    rw [mul_assoc, ← hc, ← mul_assoc, ha.2.1 k hk]
  · have e2 := ha.2.2 ϖ hϖ i hi (g * h')
    simp only [RamanujanSelberg.hecke] at e2 ⊢
    simp only [mul_assoc, ← hc]
    simpa only [mul_assoc] using e2

theorem cusp_right {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (h : RamanujanSelberg.G F n) :
    RamanujanSelberg.IsCuspForm fun g => φ (g * h) where
  cont := hφ.cont.comp (continuous_id.mul continuous_const)
  inv γ g := by simp only [mul_assoc]; exact hφ.inv γ _
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c, fun g => by simp only [mul_assoc]; exact hc _⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i i0 i1 μ _ D hD g := by simp only [mul_assoc]; exact hφ.cusp i i0 i1 μ D hD (g * h)
  ne := fun e => hφ.ne (funext fun g => by simpa using congrFun e (g * h⁻¹))

def HasCongruenceFixedVector₂ {v : RamanujanSelberg.Pl F} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (l : ℕ) : Prop := ∃ y, y ≠ 0 ∧
  ∀ g : GL (Fin n) (v.adicCompletion F), (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) →
    ρ.π g y = y

def fixSub (v : RamanujanSelberg.Pl F) (l : ℕ) : Submodule ℂ (RamanujanSelberg.G F n → ℂ) where
  carrier := {φ | ∀ g : GL (Fin n) (v.adicCompletion F),
    (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v g) = φ x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' h h' := fun g hg x => congrArg₂ (· + ·) (h g hg x) (h' g hg x)
  smul_mem' c _ h := fun g hg x => congrArg (c * ·) (h g hg x)

theorem open_stab {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} {l : ℕ} (h : φ ∈ fixSub v l) :
    IsOpen {k | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g} := by
  let H : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  have : IsOpen (H : Set (GL (Fin n) (v.adicCompletion F))) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    have ev : ∀ i j, ∀ᶠ g : GL (Fin n) (v.adicCompletion F) in 𝓝 1,
        Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ)) := fun i j => by
      have c : Continuous fun g : GL (Fin n) (v.adicCompletion F) => (g.val - 1) i j :=
        ((Units.continuous_val.sub continuous_const).matrix_elem i j)
      have hy : IsOpen {y : v.adicCompletion F | Valued.v y ≤ WithZero.exp (-(l + 1 : ℤ))} := by
        rw [show {y : v.adicCompletion F | Valued.v y ≤ WithZero.exp (-(l + 1 : ℤ))} =
          Metric.closedBall 0 (SymplecticTransfer.qv v ^ (-(l + 1 : ℤ))) from Set.ext fun y => by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_cases y0 : y = 0
            · subst y0; simp [zpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]
            obtain ⟨a, e⟩ : ∃ a, Valued.v y = WithZero.exp a :=
              ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 y0)).symm⟩
            show Valued.v y ≤ _ ↔ _
            rw [SymplecticTransfer.norm_of_val v e, e, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)]]
        exact IsUltrametricDist.isOpen_closedBall 0 (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).ne'
      exact (hy.preimage c).mem_nhds (by simp)
    have := eventually_all.2 fun i => eventually_all.2 (ev i)
    filter_upwards [this] with g hg using h g hg
  exact this

theorem local_fixed_vector_of_mem_span {k : CharactersWithLocalConditions.Fld} [NumberField k] (f : RamanujanSelberg.Form k) (hS : ArtinGalois.Aut.Sph f.φ) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n))
    (hπ : ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.satR π v = a) {ψ : RamanujanSelberg.G k f.n → ℂ} (hψ : ArtinGalois.FieldTowers.InSpan f.φ ψ) (h0 : ψ ≠ 0)
    (w : RamanujanSelberg.Pl k) (l : ℕ) (hfix : ψ ∈ fixSub w l) : HasCongruenceFixedVector₂ (π.loc w) l := by
  obtain ⟨s, a0, rfl⟩ := hψ
  have e : (fun g => ∑ h ∈ s, a0 h * f.φ (g * h)) = ∑ h ∈ s, a0 h • fun g => f.φ (g * h) := by
    funext g; simp [Finset.sum_apply]
  rw [e] at h0 hfix
  choose c hc using fun h => ArtinGaloisProofs.b1_b91.cen_char (cusp_right f.cusp h)
  obtain ⟨t, b, c₀, -, hne, hmem, hcc⟩ := ArtinGaloisProofs.b1_b91.cen_split (fun h => ⇑(c h)) (fun h g => f.φ (g * h)) hc
    (fixSub w l) (fun χ hχ z g hg x => by
      show χ _ = χ _
      rw [← mul_assoc, hχ g hg]) s a0 h0 hfix
  have hC : (∑ h ∈ t, b h • fun g => f.φ (g * h)) ∈ ArtinGaloisProofs.b1_b91.cuspSub := Submodule.sum_mem _ fun h _ =>
    Submodule.smul_mem _ _ ⟨(cusp_right f.cusp h).cont, (cusp_right f.cusp h).inv, (cusp_right f.cusp h).bdd,
      (cusp_right f.cusp h).cusp⟩
  have hZ : (∑ h ∈ t, b h • fun g => f.φ (g * h)) ∈ ArtinGaloisProofs.b1_b91.cenSub c₀ := Submodule.sum_mem _ fun h hh => by
    by_cases eb : b h = 0
    · rw [eb, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (hcc h hh eb ▸ hc h)
  let g : RamanujanSelberg.Form k := ⟨f.n, f.pos, _, ⟨hC.1, hC.2.1, fun z => ⟨c₀ z, hZ z⟩, hC.2.2.1, hC.2.2.2, hne⟩⟩
  have hg : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, ∀ a, RamanujanSelberg.Sat u f.φ a → RamanujanSelberg.Sat u g.φ a := by
    filter_upwards [(eventually_all_finset t).2 fun h _ => sat_right (φ := f.φ) h] with u hu a ha
    exact Submodule.sum_mem (ArtinGaloisProofs.b1_b91.satSub u a ha.1) fun h hh => Submodule.smul_mem _ _ (hu h hh a ha)
  obtain ⟨π', hU, hl⟩ := RamanujanSelberg.down k g
  have hs : ∀ v a, RamanujanSelberg.Sat v g.φ a → (π'.loc v).Sph ∧ RamanujanSelberg.satR π' v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n g.φ π' v hl).1 a h
  have ae : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hg, hS] with u hu ⟨a, ha⟩
    exact ((hs u a (hu a ha)).2).trans (hπ u a ha).symm
  obtain ⟨e, he⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds k f.n π' π f.pos ae w).1
  obtain ⟨y, y0, ha⟩ := hl.1 w (open_stab hmem)
  exact ⟨e y, fun z => y0 (e.map_eq_zero_iff.1 z), fun x hx => by rw [← he, RamanujanSelberg.HeckeCosetSatake.ann_one ha x (hmem x hx)]⟩

theorem mem_integral_of_congruent_one {v : RamanujanSelberg.Pl F} {l : ℕ} {g : GL (Fin n) (v.adicCompletion F)}
    (hg : ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) : g ∈ RamanujanSelberg.KO v n := by
  have lt : ∀ i j, Valued.v ((g.val - 1) i j) < 1 := fun i j => (hg i j).trans_lt (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  let O := v.adicCompletionIntegers F
  let N : Matrix (Fin n) (Fin n) O := fun i j => ⟨(g.val - 1) i j, (lt i j).le⟩
  have hN : N.map O.subtype = g.val - 1 := rfl
  have hr : (1 + N).map (IsLocalRing.residue O) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.one_apply]
    have : IsLocalRing.residue O (N i j) = 0 := (IsLocalRing.residue_eq_zero_iff _).2
      (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 (lt i j))
    rw [this, add_zero]; split_ifs <;> simp
  have hu : IsUnit (1 + N).det := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hr, Matrix.det_one]; exact one_ne_zero)
  refine ⟨(1 + N).nonsingInvUnit hu, Units.ext ?_⟩
  show (1 + N).map O.subtype = g.val
  rw [Matrix.map_add _ (map_add _), hN, Matrix.map_one _ (map_zero _) (map_one _), add_sub_cancel]

end ArtinGaloisProofs.B3fin
