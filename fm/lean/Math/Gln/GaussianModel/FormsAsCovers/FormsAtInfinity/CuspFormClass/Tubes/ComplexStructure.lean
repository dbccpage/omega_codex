import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ChainLabels
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.LatticeDoubleCosets

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.Tubes

open Grand NumberField Patch FormsAsCovers.Tube
open FormsAsCovers.Graph (IsGauss)
open Matrix hiding vec
open Near.Copy (IsBases)
open mixedEmbedding (mixedSpace)
open RamanujanBound.Cusp (compArch global)
open RamanujanBound.Cusp.Spectrum (archGL)
open Tests.Cusp (rep)
open Tests.Global (adelic)
open scoped Classical

variable {n k : ℕ}

noncomputable def realBasis (K : Complexify n k) : GL (Fin k) ℂ →* GL (Fin n) ℝ := Units.map (Polar.toReal K : Matrix (Fin k) (Fin k) ℂ →* _)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)} {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedSpace (Fld n))}

structure Matches (K : Complexify n (frank n)) (ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedSpace (Fld n))) : Prop where
  complex : IsTotallyComplex (Fld n)
  entry (w g a b) : (ι g a b).2 w = g a b
  gauss : ∃ j : GaussianInt →+* 𝓞 (Fld n), ∀ w z, (mixedEmbedding (Fld n) (j z)).2 w = z
  rep (g) : rep n (archGL (ι g)) = adelic (realBasis K g, 1)

variable [IsGauss (Fld n)]

theorem exists_integral (hi : i * i = -1) (two : fdeg n = 2) : ∃ (K : Complexify n (frank n)) (t l : _),
    (∃ φ : GaussianInt ≃+* 𝓞 (Fld n), φ ⟨0, 1⟩ = i ∧ ∀ γ, Polar.toInt K γ = toInt (Tube.coords n).vec (γ.map φ)) ∧ IsBases i K t l := by
  obtain ⟨φ, eφ⟩ := Pole.exists_gaussian hi two
  obtain ⟨a, tr⟩ : ∃ a, ∀ z, (Tube.coords n).tr (φ z) = (a * z).re :=
    ⟨⟨(Tube.coords n).tr 1, -(Tube.coords n).tr i⟩, fun z => by rw [eφ, map_add, map_zsmul, map_zsmul]; simp [mul_comm]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := by
    let j : Fin (frank n) := ⟨0, fieldRank_pos n⟩
    let L : (Fin n → ℤ) →+ ℤ := .mk' (fun u => (φ.symm ((Tube.coords n).vec.symm u j)).re) (by simp)
    obtain ⟨w, e⟩ : ∃ w, ∀ u, L u = u ⬝ᵥ w := ⟨_, L.toIntLinearMap.pi_apply_eq_sum_univ⟩
    obtain ⟨w, rfl⟩ := (Tube.coords n).covec.surjective w
    have this (z : GaussianInt) : (a * (φ.symm (w j) * z)).re = z.re := by
      have := e ((Tube.coords n).vec (Pi.single j (φ z)))
      rw [dotProduct_comm, Coords.pair] at this
      rw [← tr]; simpa [L] using this.symm
    simp only [← mul_assoc] at this
    refine .of_mul_eq_one (φ.symm (w j)) ?_
    generalize a * φ.symm (w j) = b at this
    exact Zsqrtd.ext (by simpa using this 1) (by simpa using this ⟨0, 1⟩)
  obtain ⟨K, eK⟩ := exists_complexify ((Tube.coords n).vec.symm.trans (.piCongrRight fun _ => φ.symm.toAddEquiv.trans (DistribMulAction.toAddEquiv _ a)))
  replace eK (v j) : K.f ((Tube.coords n).vec v) j = a * φ.symm (v j) := by simp [eK, Units.smul_def]
  obtain ⟨t, l, pair⟩ := Deep.exists_isPair K
  refine ⟨K, t, l, ⟨φ, by simp [eφ], fun γ => Polar.ext_int K ((Tube.coords n).vec.surjective.forall.2 fun v => funext fun j => by
    rw [Polar.f_toInt, toInt_mulVec, eK]; simp [mulVec, dotProduct, eK, Finset.mul_sum, mul_left_comm])⟩,
    ext_of_mulVec_single fun b => (mulVec_single_one ..).trans (K.f.symm_apply_eq.2 (funext fun j => ?_)), pair, fun {c h} f m s j => ⟨?_, ?_⟩⟩
  · obtain ⟨v, e⟩ := (Tube.coords n).vec.surjective (Pi.single b 1)
    rw [← e, Graph.GraphBandOrders.acting, scalar_mulVec]
    simp [eK, φ.symm_apply_eq.2 (show i = φ ⟨0, 1⟩ by simp [eφ]), mul_left_comm]
  · let b : (Fld n)ˣ := Units.map ((algebraMap _ (Fld n)).comp φ.toRingHom).toMonoidHom a⁻¹
    have four : b ^ 4 = 1 := by rw [← map_pow, show a⁻¹ ^ 4 = 1 from Units.ext (Pole.pow_four a⁻¹.isUnit), map_one]
    have zero : c.fieldAnomaly b = 0 := by simpa [zpow_ofNat, four] using f.fieldAnomaly_zpow b 4
    have := s.age_smul f m (b := b) (a := φ a⁻¹.1) rfl (zero ▸ s.duration_pos) (v := Pi.single j 1) (by simp)
    rw [zero, add_zero] at this
    refine .trans (congrArg _ (K.f.injective (funext fun r => GaussianInt.toComplex_injective ((congrFun ((K.comm _).symm.trans (pair.left j)) r).trans ?_)))) this
    by_cases e : r = j <;> simp [eK, e]
  refine congrArg _ (dotProduct_eq _ _ fun u => ?_)
  have := pair.right j fun r => u r
  rw [K.comm] at this
  refine .trans (b := (K.f u j).re) (Int.cast_injective (α := ℝ) (by simpa [dotProduct, atomVec, Tests.Flat.int_apply] using this)) ?_
  obtain ⟨v, rfl⟩ := (Tube.coords n).vec.surjective u
  rw [eK, ← tr, Coords.pair]; simp

theorem exists_bases (hi : i * i = -1) (two : fdeg n = 2) {v} (e : ∀ g a b, (ι g a b).2 v = g a b) :
    ∃ (i : 𝓞 (Fld n)) (K t l : _), i * i = -1 ∧ IsBases i K t l ∧ Matches K ι := by
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  have cx : IsTotallyComplex (Fld n) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
    have := congrArg (InfinitePlace.embedding_of_isReal r) sq
    rw [map_mul, map_neg, map_one] at this; nlinarith⟩
  have one (w) : w = v := Fintype.card_le_one_iff.1 (by
    have := IsTotallyComplex.finrank (Fld n)
    change fdeg n = 2 * Fintype.card _ at this; omega) ..
  have ext {a b : mixedSpace (Fld n)} (h : a.2 v = b.2 v) : a = b :=
    Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (cx.1 w))) (funext fun w => one w ▸ h)
  let σ : 𝓞 (Fld n) →+* ℂ := v.1.embedding.comp (algebraMap _ _)
  obtain ⟨i, hi, pos⟩ : ∃ i : 𝓞 (Fld n), i * i = -1 ∧ σ i = Complex.I := by
    obtain h | h := mul_self_eq_mul_self_iff.1 (show σ i * σ i = Complex.I * Complex.I by rw [← map_mul, hi]; simp)
    exacts [⟨i, hi, h⟩, ⟨-i, by simpa, by simp [h]⟩]
  obtain ⟨K, t, l, ⟨φ, eφ, int⟩, bases⟩ := exists_integral hi two
  have gauss (z) : (mixedEmbedding (Fld n) (φ z)).2 v = z :=
    RingHom.congr_fun (Zsqrtd.hom_ext (σ.comp φ.toRingHom) GaussianInt.toComplex ((congrArg σ eφ).trans (by simp [pos, GaussianInt.toComplex_def]))) z
  refine ⟨i, K, t, l, hi, bases, cx, fun w => one w ▸ e, ⟨φ.toRingHom, fun w => one w ▸ gauss⟩, fun g => ?_⟩
  obtain ⟨r, -, real⟩ := Tests.Cusp.exists_real n
  let m : Matrix (Fin (frank n)) (Fin (frank n)) ℂ →ₗ[ℝ] Matrix (Fin (frank n)) (Fin (frank n)) (mixedSpace (Fld n)) :=
    (LinearMap.inr ℝ _ _ ∘ₗ .pi fun _ => .id).mapMatrix
  have key (γ : Matrix _ _ GaussianInt) (ne : γ.det ≠ 0) : r (m (Polar.complex γ)) = Polar.toReal K (Polar.complex γ) := by
    let δ := GeneralLinearGroup.mkOfDetNeZero (((algebraMap _ (Fld n)).comp φ.toRingHom).mapMatrix γ) (by rw [← RingHom.map_det]; simpa)
    rw [show m (Polar.complex γ) = (compArch (global δ)).1 from Matrix.ext fun a b => ext ((gauss _).symm.trans
      (congrArg (·.2 v) (GaussianFoundations.Ideles.arch_algebraMap _).symm)), ← real, ← Polar.over_real]
    change (rep n (global δ)).1.map Prod.fst = (Polar.toInt K γ).map Int.cast
    rw [Tests.Cusp.val_rep, int, show Tests.Cusp.repMat n (global δ).1 = _ from Tests.Cusp.repMat_int (γ.map φ)]
    ext; simp
  have single (a b) (z : GaussianInt) (ne : 1 + z ≠ 0) : r (m (single a b z)) = Polar.toReal K (single a b z) := by
    have := key (1 + single a b z) (by
      obtain rfl | h := eq_or_ne a b
      · rw [← diagonal_single, ← diagonal_one, diagonal_add, det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun c _ => by by_cases h : c = a <;> simp [h, ne]
      · exact (det_transvection_of_ne a b h z).trans_ne one_ne_zero)
    rw [map_add, map_add, map_add, map_add, key 1 (by simp), add_right_inj] at this
    simpa using this
  have all (A) : r (m A) = Polar.toReal K A := by
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add _ _ a b => simp only [map_add, a, b]
    | h_std_basis a b z =>
      rw [show Matrix.single a b z = z.re • Matrix.single a b ((1 : GaussianInt) : ℂ) + z.im • Matrix.single a b ((⟨0, 1⟩ : GaussianInt) : ℂ) by
        simp [← single_add, GaussianInt.toComplex_def]]
      simp only [map_add, map_smul, single a b 1 (by decide), single a b ⟨0, 1⟩ (by decide)]
  have fin : 𝔸.finiteGL (rep n (archGL (ι g))) = 1 := by
    simp [Tests.Cusp.rep_eq, reframe, (finiteGL_restrictScalarsGL_eq_one (g := archGL (ι g))).2 (by simp)]
  have := real (archGL (ι g))
  rw [show (compArch (archGL (ι g))).1 = m g.1 from Matrix.ext fun a b => ext (by simp [e, m]), all] at this
  exact Units.ext (Matrix.ext fun a b => Prod.ext (congrFun₂ this a b) ((congrArg (·.1 a b) fin).trans (by
    rw [Tests.Global.adelic_apply]; by_cases h : a = b <;> simp [h])))

end FormsAsCovers.Infinity.True.Tubes
