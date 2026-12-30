import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_r1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem matrix_fin_one_eq_of_det_eq₂ {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A.det = B.det) : A = B := by
  ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_unique] using h

theorem monodromy_rank_one_eq_zero {x : LocalCorrespondence.LF} (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have h : V.N.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
  exact matrix_fin_one_eq_of_det_eq₂ (by rw [IsNilpotent.eq_zero ⟨k, h⟩, Matrix.det_zero])

theorem inv_top_iff {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) :
    V.inv = ⊤ ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1 := by
  unfold WD.inv
  constructor
  · intro h w hw
    have h1 : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker (V.ρ w - 1).mulVecLin := by
      rw [← h]; exact (iInf_le _ w).trans (iInf_le _ hw)
    have h2 : (V.ρ w - 1).mulVecLin = 0 := LinearMap.ker_eq_top.1 (top_le_iff.1 h1)
    have h' : Matrix.toLin' (V.ρ w - 1) = 0 := h2
    exact sub_eq_zero.1 (Matrix.toLin'.map_eq_zero_iff.1 h')
  · intro h
    refine eq_top_iff.2 (le_iInf fun w => le_iInf fun hw => ?_)
    rw [h w hw, sub_self]
    intro y _
    simp

theorem unramified_rank_one_iff_det {x : LocalCorrespondence.LF} (V : WD x 1) : V.Unr ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → (V.ρ w).det = 1 :=
  ⟨fun h w hw => by rw [(inv_top_iff V).1 h.2 w hw, Matrix.det_one],
   fun h => ⟨monodromy_rank_one_eq_zero V, (inv_top_iff V).2 fun w hw => matrix_fin_one_eq_of_det_eq₂ (by rw [h w hw, Matrix.det_one])⟩⟩

theorem q_zpow {x : LocalCorrespondence.LF} (d : ℤ) : (x.q : ℝ) ^ d = 1 ↔ d = 0 := by
  have h1 : (1 : ℝ) < x.q := by
    show (1 : ℝ) < (Ideal.absNorm x.v.asIdeal : ℕ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  constructor
  · intro h; exact zpow_right_injective₀ (by linarith) h1.ne' (by simpa using h)
  · rintro rfl; simp

variable {F : Type} [Field F] [NumberField F]

theorem unr_iff (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (v : RamanujanSelberg.Pl F) :
    Unr v χ.φ ↔ ∀ u : (lf v).Kˣ, ‖(u : (lf v).K)‖ = 1 → loc χ v u = 1 := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨c, hc⟩ := ofForm_ex hM hL χ (sph_one hk χ hn)
  rw [← ((hNP a ε r hL F χ c hc).2.2.1 v)]
  have hart : ∀ w, loc χ v (a (lf v) w) = ((c.fin v).ρ w).det := local_component_artin_map_eq_det hM hL χ hn c hc v
  obtain ⟨hcn, -⟩ := hc
  obtain ⟨cn, cfin, cre, cco, cdr, cdc, cunr⟩ := c
  change χ.n = cn at hcn
  rw [hn] at hcn
  subst hcn
  change (cfin v).Unr ↔ _
  rw [unramified_rank_one_iff_det]
  constructor
  · intro h u hu
    obtain ⟨w, rfl⟩ := (hL.1 (lf v)).1 u
    rw [hart]; apply h; rwa [(hL.1 (lf v)).2.1 w, q_zpow] at hu
  · intro h w hw
    rw [← hart]; apply h; rw [(hL.1 (lf v)).2.1 w, hw, zpow_zero]

theorem loc_mul (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (v : RamanujanSelberg.Pl F) (y y' : (lf v).Kˣ) :
    loc χ v (y * y') = loc χ v y * loc χ v y' := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn; subst hn
  rw [loc_mk, loc_mk, loc_mk, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, map_mul, map_mul, map_mul]

theorem loc_norm (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (v : RamanujanSelberg.Pl F) (y : (lf v).Kˣ) : ‖loc χ v y‖ = 1 := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn; subst hn
  rw [loc_mk]; exact ArtinGaloisProofs.e_tw.chr_norm cu _

theorem loc_cont' (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (v : RamanujanSelberg.Pl F) : Continuous (loc χ v) := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn; subst hn
  exact loc_cont pos cu

theorem loc_prod (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (χ χ' ξ : RamanujanSelberg.Form F) (h1 : χ.n = 1) (h2 : χ'.n = 1)
    (h3 : ξ.n = 1) (h : EqAtAlmostAllPlaces (cuspFormDatum ξ) (cuspFormDatum χ * cuspFormDatum χ')) (v : RamanujanSelberg.Pl F) (y : (lf v).Kˣ) :
    loc ξ v y = loc χ v y * loc χ' v y := by
  have s1 := sph_one hk χ h1
  have s2 := sph_one hk χ' h2
  obtain ⟨n, pos, φ, cu⟩ := χ
  obtain ⟨n', pos', φ', cu'⟩ := χ'
  change n = 1 at h1; change n' = 1 at h2; subst h1; subst h2
  let τ : RamanujanSelberg.Form F := ⟨1, pos, ArtinGaloisProofs.e_tw.twist cu' φ, ArtinGaloisProofs.e_tw.cusp_twist cu' cu⟩
  have hτ : loc τ v y = loc ⟨1, pos, φ, cu⟩ v y * loc ⟨1, pos', φ', cu'⟩ v y := by
    rw [loc_mk pos' cu']
    show ArtinGaloisProofs.e_tw.twist cu' φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) / ArtinGaloisProofs.e_tw.twist cu' φ 1 =
      φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) / φ 1 * _
    simp only [ArtinGaloisProofs.e_tw.twist, map_one, mul_one]
    ring
  have hN : ArtinGalois.Pair.Near τ ξ := by
    filter_upwards [h, s1, s2] with u hu ⟨a, ha⟩ ⟨b, hb⟩ m hm
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
    obtain ⟨z', rfl⟩ := Multiset.card_eq_one.1 hb.1
    have ht := ArtinGaloisProofs.e_tw.sat_twist cu' ha hb
    rw [hu m hm]
    show ps (sat (ArtinGaloisProofs.e_tw.twist cu' φ) u) m = ps (sat φ u) m * ps (sat φ' u) m
    rw [ArtinGaloisProofs.e_tw.sat_eq (ArtinGaloisProofs.e_tw.cusp_twist cu' cu).ne ht, ArtinGaloisProofs.e_tw.sat_eq cu.ne ha, ArtinGaloisProofs.e_tw.sat_eq cu'.ne hb]
    simp [ps, mul_pow, mul_comm]
  rw [← hτ, loc_near hM hNP hk τ ξ rfl h3 hN v]

end ArtinGaloisProofs.e_r1
