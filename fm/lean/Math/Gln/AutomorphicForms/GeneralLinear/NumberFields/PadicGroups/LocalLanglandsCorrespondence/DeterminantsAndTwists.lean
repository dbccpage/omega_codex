import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.DeterminantsFromTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (Weil IsArtinMap)

namespace BijectionDeterminantsTwists
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {a : Weil t →ₜ* (kv v)ˣ} {n : ℕ}
theorem central {π : Irr v n} {A : Space L n} (h : π.Fits A) {w} (hw : w ∈ A.W) : Pairs.Central π.central w := fun z g => by
  obtain ⟨Λ, b⟩ := h
  obtain ⟨x, -, rfl⟩ := b.surjOn hw
  rw [Adm.coef, rep_mul, π.scalarMatrix_action_eq_central_smul, map_smul]; rfl
def coeChar (ξ : (kv v)ˣ →ₜ* Circle) : (kv v)ˣ →* ℂ := Circle.coeHom.comp ξ.toMonoidHom
omit [AdeleTopologyProperties K] in
theorem continuous_coeChar (ξ : (kv v)ˣ →ₜ* Circle) : Continuous (coeChar ξ) := continuous_subtype_val.comp ξ.continuous
variable (H : Setting t L R) (ha : IsArtinMap t v a) {M : Model t L n}
include H ha
theorem cusp_det [Footing] (hM : M ∈ cuspModels t L R n) (g : CompletionLanglandsSubgroup t) : ∃ U : unitaryGroup (Fin n) ℂ, (∀ j, (U.val ^ j).trace = M.φ (g ^ j)) ∧ ∀ w ∈ M.W, ∀ y, w (blockScalarDiagonal n (a (toWeil g)) * y) = U.val.det * w y := by
  obtain ⟨π, _, ⟨φ, hφ, i, c, rfl⟩, b, e⟩ := hM
  obtain ⟨ρ, d, u, f⟩ := M.char
  have := ((Deligne.endClassOf.2 K).2 R H.good H.recAt p t v a _ _ _ _ ha c).1 ⟨ρ.codRestrict _ u, d.subtype_mk _⟩ (fun g => (f g).trans (congrFun e g)) g
  exact ⟨⟨_, u g⟩, fun j => by rw [← f, map_pow], fun w k y => (central b k _ y).trans
    (congrArg (· * _) (π.scalar_unique fun x => (π.scalarMatrix_action_eq_central_smul _ x).symm.trans (LinearMap.congr_fun this x)))⟩
theorem cusp_twist [Footing] (ξ : (kv v)ˣ →ₜ* Circle) (hM : M ∈ cuspModels t L R n) :
    ∃ M' ∈ cuspModels t L R n, M'.φ = (fun g => coeChar ξ (a (toWeil g))) * M.φ ∧ Set.MapsTo (Pairs.twist (n := n) (coeChar ξ)) M.W M'.W := by
  obtain ⟨π, _, ⟨φ, hφ, i, c, rfl⟩, ⟨Λ, b⟩, e⟩ := hM
  obtain ⟨φ', hφ', ρ, i', c', d, f⟩ := ((Deligne.endClassOf.2 K).2 R H.good H.recAt p t v a _ _ _ _ ha c).2.1 ξ
  obtain rfl : ρ = Pairs.Twists.twistRep π.ρ (coeChar ξ) := MonoidHom.ext d
  obtain ⟨M', k, k', l⟩ := CuspWhittakerModels.exists_mem H c'
  refine ⟨M', k, funext fun g => ?_, ?_⟩
  · rw [k', e, Pi.mul_apply, mul_comm]; exact f (toWeil g) g.1.2
  · rw [l, CuspWhittakerModels.model_twist, CuspWhittakerModels.eq_model c H.std b]; exact Set.mapsTo_image _ _
variable (hpar : Built L R par)
include hpar
theorem det [Footing] (g : CompletionLanglandsSubgroup t) (π : Irr v n) : IsDet (fun j => par π (g ^ j)) (π.central (a (toWeil g))) := by
  induction n, π using induction L with
  | tempered n π h =>
    obtain ⟨M, ⟨ι, U, N, hN, b, c, -⟩, d, e⟩ := hpar.byLimits.model h
    choose A f k using fun i => cusp_det H ha (hN i) g
    obtain ⟨z, l, l'⟩ := isDet_limit U A fun j => (tendsto_pi_nhds.1 c (g ^ j)).congr fun i => (f i j).symm
    obtain ⟨w, o, o'⟩ := M.W.exists_mem_ne_zero_of_ne_bot M.ne
    obtain ⟨⟨y, r⟩, _, x, s, s'⟩ := And.intro (Function.ne_iff.1 o') (b o)
    rwa [e, mul_right_cancel₀ r ((central d o _ y).symm.trans (tendsto_nhds_unique (tendsto_pi_nhds.1 s' _) ((l'.mul (tendsto_pi_nhds.1 s' y)).congr fun i => (k i _ (s i).1 y).symm)))]
  | twist n π π' x b c =>
    simpa [hpar.bijection.twist π π' x b, b.central, absPow_pow, absPow_artin ha, BoundedParameterInverseRoots.nu_pow] using c.mul (nu x g) (by simpa using ParameterSlopeDecomposition.param_one (hpar.bijection.parameter π))
  | datum n m m' h π x τ τ' b c d => rw [(datum hpar b).2.2, b.2.2.central]; exact c.add d
theorem unitary [Footing] (ξ : (kv v)ˣ →ₜ* Circle) (π π' : Irr v n) (tw : π.Twist π' (coeChar ξ)) : par π' = (fun g => coeChar ξ (a (toWeil g))) * par π := by
  have co := continuous_coeChar ξ
  induction n, π using induction L with
  | tempered n π h =>
    obtain ⟨M, ⟨ι, U, N, hN, b, c, -⟩, ⟨Λ, d⟩, e⟩ := hpar.byLimits.model h
    choose N' f k k' using fun i => cusp_twist H ha ξ (hN i)
    have l x : (π.twist _ co).matrixCoefficientLinearMap Λ x ∈ limits U fun i => (N' i).toSpace := by
      obtain ⟨⟨e, y, r, r'⟩, e', s⟩ := And.intro (b (d.mapsTo (Set.mem_univ x))) (exists_level_char co n)
      obtain ⟨e'', u, u'⟩ := e.exists_le e'
      refine ⟨e'', fun i => Pairs.twist (coeChar ξ) (y i), fun i => ⟨k' i (r i).1, fun κ o o' g => ?_⟩, tendsto_pi_nhds.2 fun g => ?_⟩
      · simp only [Pairs.twist, map_mul, (r i).2 κ o fun _ _ => (o' _ _).trans u, s κ (Level.mono u' (Level.mem_grp.2 o')), mul_one]
      · simpa [Pairs.twist, Adm.coef, mul_comm] using (tendsto_pi_nhds.1 r' g).mul_const (coeChar ξ g.det)
    obtain ⟨x, z⟩ := exists_ne (0 : π.V)
    replace z : (π.twist _ co).matrixCoefficientLinearMap Λ x ≠ 0 := (map_ne_zero_iff _ ((π.twist _ co).coef_injective (Lim.whittaker d).1)).2 z
    obtain ⟨M', r, r'⟩ := Lim.exists_limit H.place H.coherent₀ f ⟨_, l x, z⟩
    have s : M' ∈ limitModels t L R n := ⟨ι, U, N', f, r⟩
    rw [(hpar.bijection.injective _ _).2 ((tw.iso_iff (π.twist_twist _ co)).1 (.refl π)), e, hpar.byLimits.eq₁ H s (Lim.fits_of_map (Lim.regular H.coherent₁ s) _
      (DFunLike.ne_iff.2 ⟨x, z⟩) (fun x => r'.ge (l x)) fun x y => congrFun ((π.twist _ co).coef_move Λ y x))]
    exact tendsto_nhds_unique r.2.1 (by simp only [k]; exact c.const_mul _)
  | twist n π σ x b c =>
    have := π.twist_twist _ co
    rw [hpar.bijection.twist _ π' x (((this.symm.trans b).trans tw).of_eq fun g => by simp [char_ne_zero, mul_right_comm]), c _ this, hpar.bijection.twist π σ x b, mul_left_comm]
  | datum n m m' h π x τ τ' b c d =>
    obtain ⟨e, e', f⟩ := datum hpar b
    have : Automorphic.IsChar 1 fun g => coeChar ξ (a (toWeil g)) := Automorphic.isChar_one_iff.2
      ⟨co.comp (a.continuous.comp (by unfold toWeil; fun_prop)), fun _ => Circle.norm_coe _, fun g g' => by rw [← map_mul, ← map_mul]; rfl⟩
    replace c := c _ (τ.twist_twist _ co)
    replace d := d _ (τ'.twist_twist _ co)
    rw [(hpar.bijection.langlands h π' _ _ x (c ▸ slopes_mul this e) (d ▸ slopes_mul this e')).1 (b.2.2.twist tw (τ.twist_twist _ co) (τ'.twist_twist _ co)), c, d, f, mul_add]
end BijectionDeterminantsTwists

theorem s_twists [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : Built L R par) {a : Deligne.Weil t →ₜ* (SpinorDefinitions.kv v)ˣ} (ha : Deligne.IsArtinMap t v a) : St_twists a par := by
  refine ⟨fun n π r h g => LinearMap.ext fun x => ?_, fun n π π' χ g h => ?_⟩
  · rw [(BijectionDeterminantsTwists.isDet_matrix (r g) fun j => by rw [← map_pow, h]).unique (BijectionDeterminantsTwists.det H ha hpar g π)]
    exact π.scalarMatrix_action_eq_central_smul _ x
  · obtain ⟨ξ, x, e⟩ := BijectionDeterminantsTwists.quasi χ
    have := π.twist_twist _ (BijectionDeterminantsTwists.continuous_coeChar ξ)
    beta_reduce
    rw [hpar.bijection.twist _ π' x ((this.symm.trans h).of_eq fun g => by rw [e]; exact inv_mul_cancel_left₀ (char_ne_zero _ _) _), BijectionDeterminantsTwists.unitary H ha hpar ξ π _ this, e,
      Pi.mul_apply, ← BijectionDeterminantsTwists.absPow_artin ha]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end GeneralLinearForms.LocalBijection
