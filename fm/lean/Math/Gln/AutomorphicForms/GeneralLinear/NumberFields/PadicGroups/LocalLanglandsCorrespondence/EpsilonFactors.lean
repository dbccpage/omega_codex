import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.LocalConstantsContinuity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

namespace EpsilonFactorSign
open GeneralLinearForms.Pairs GeneralLinearForms.Deligne LocalConstantContinuity
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {n m : ℕ} {ε : Constants} {B : Space L m} {e e' : ℂ}
def Sign (B : Space L m) (e : ℂ) : Prop := ∀ w ∈ B.W, conj (w (-1)) = e * conj (w 1)
theorem exists_sign (B : Space L m) : ∃ e ≠ 0, Sign B e := by
  obtain ⟨ω, a, b⟩ := B.centre
  refine ⟨conj (ω (-1)), (map_ne_zero _).2 (norm_ne_zero_iff.1 (a _ ▸ one_ne_zero)), fun w h => ?_⟩
  rw [← map_mul, ← b w h]
  congr 2; ext i j; by_cases c : i = j <;> simp [blockScalarDiagonal, c]
theorem sign_unique (h : Sign B e) (h' : Sign B e') : e = e' := by
  obtain ⟨w, a, b⟩ := B.exists_one
  simpa [b] using (h w a).symm.trans (h' w a)
theorem sign_of {σ : Irr v m} (c : whittakerModel σ.ρ L.ψ⁻¹ = {w | star w ∈ B.W}) (h : σ.ρ (-1) = e • 1) : Sign B e := fun w a => by
  obtain ⟨Λ, x, -, b⟩ := CuspWhittakerModels.mem_model.1 (c.ge (show star (star w) ∈ B.W by rwa [star_star]))
  rw [show conj (w _) = _ from congrFun b (-1), show conj (w _) = _ from congrFun b 1]; simp [CuspWhittakerModels.coef, h]
theorem sign_limit {ι : Type} {U : Ultrafilter ι} {A : ι → Space L m} {c : ι → ℂ} (l : ↑B.W ⊆ limits U A) (h : ∀ i, Sign (A i) (c i)) (h' : Sign B e) : Tendsto c U (𝓝 e) := by
  obtain ⟨w, a, b⟩ := B.exists_one
  obtain ⟨_, x, d, f⟩ := l a
  have k g := (continuous_conj.tendsto _).comp (tendsto_pi_nhds.1 f g)
  have ne : conj (w 1) ≠ 0 := by simp [b]
  rw [← mul_div_cancel_right₀ e ne, ← h' w a]
  exact ((k _).div (k 1) ne).congr' (((k 1).eventually_ne ne).mono fun i z => div_eq_of_eq_mul z (h i _ (d i).1))
omit [AdeleTopologyProperties K] in
theorem onWeil_extend (φ : CompletionLanglandsSubgroup t → ℂ) : onWeil t (Function.extend Subtype.val φ 0) = φ ∘ up := funext fun w => Subtype.val_injective.extend_apply φ 0 (up w)
omit [AdeleTopologyProperties K] in
theorem isChar {d} {φ : CompletionLanglandsSubgroup t → ℂ} (h : Automorphic.IsChar d φ) (y : ℝ) : Automorphic.IsChar d (φ ∘ up * normPow t y) :=
  ((BoundedParameterInverseRoots.isChar_twist y h).comp up continuous_up).of_eq rfl fun w => (mul_comm _ _).trans (congrArg _ (nu_up _ w))
theorem monodromy_limit {ι : Type} {U : Filter ι} {d} {z : ι → Fin d → ℂ} {z'} (l : Tendsto z U (𝓝 z')) {β : ι → Multiset ℂ} (h : ∀ᶠ i in U, β i = List.ofFn (z i) ∧ ∀ j, ‖z i j‖ = ‖z' j‖) (Q c) :
    Tendsto (fun i => monodromy Q ((β i).map (· * c))) U (𝓝 (monodromy Q (Multiset.map (· * c) (List.ofFn z')))) := by
  have E (x : Fin d → ℂ) : monodromy Q (Multiset.map (· * c) (List.ofFn x)) = ∏ j, (-(x j * c) / (‖x j‖ * ‖c‖ : ℝ)) ^ ⌊-2 * Real.logb Q (‖x j‖ * ‖c‖)⌋₊ := by
    simp only [monodromy, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp, norm_mul]
  rw [E]
  refine (tendsto_finsetProd _ fun j _ => (((tendsto_pi_nhds.1 l j).mul_const c).neg.div_const _).pow _).congr' (h.mono fun i a => ?_)
  simp only [a.1, E, a.2]
variable (ε) in
def Keeps (le : m ≤ n) (M : Model t L n) (M' : Model t L m) : Prop := ∀ β w a e (y : ℝ), M.Equation M'.toSpace le β w a → Sign M'.toSpace e →
  w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - (1 / 2 + y * I)) = e ^ (n - 1) * factor ε t v (Function.extend Subtype.val (M.φ * star M'.φ) 0) β y
variable (H : Setting t L R) (hε : IsDeligneLanglands ε) (le : m ≤ n) {M : Model t L n} {M' : Model t L m}
include H hε
theorem cusp [Footing] (h : M ∈ cuspModels t L R n) (h' : M' ∈ cuspModels t L R m) : Keeps ε le M M' := fun β w a e y E s => by
  obtain ⟨ε₀, -, D⟩ := endConstantsOf
  obtain ⟨_, _, _, r, E'⟩ := H.coherent₀ n m le M h M' h'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (CoherentFamilyUniqueness.unique E E')
  obtain ⟨N, hN, c, d⟩ := (H.symmetric₀ m M' h').1
  obtain ⟨π, _, ⟨φ, hφ, i, b, rfl⟩, f, g⟩ := id h
  obtain ⟨σ, _, ⟨φ', hφ', i', b', rfl⟩, f', g'⟩ := id hN
  obtain ⟨e', β', P, -, s', r', k, F⟩ := ((D K).2 R H.good H.recAt).2 _ _ le p t v _ _ _ _ _ _ _ i i' H.place H.std L.unif b b'
  have I := Lim.model_inv (B := M'.toSpace) (Lim.regular H.coherent₀ hN) f' (by rw [d, Set.image_image]; exact (Set.image_id _).symm.trans (Set.image_congr fun w _ => (Lim.bar_bar w).symm))
  obtain rfl := sign_unique s (sign_of I s')
  obtain rfl := s_rootsUnique K (s_degrees K) p t v _ _ _ _ H.place (fun _ _ => rfl) r (CuspWhittakerModels.roots_of r' fun x => by rw [← c, g, g']; rfl)
  rw [Lim.model_eq (Lim.regular H.coherent₀ h) f, I] at F
  obtain ⟨G, ⟨x, hx, u⟩, G0⟩ := CoherentFamilyUniqueness.exists_ne E (1 / 2 + y * Complex.I)
  obtain ⟨_, _, r1, r2, q1⟩ := E.2.2.equation x hx
  obtain ⟨_, _, r1', r2', q2⟩ := F.equation x hx
  rw [Zeta.ratio_unique r1 u, Zeta.ratio_unique r2 r2'] at q1
  rw [Zeta.ratio_unique r1' u] at q2
  rw [mul_right_cancel₀ G0 ((q1 _).symm.trans (q2 _)), k, Deligne.factor, Deligne.factor, onWeil_extend, ((D K).1 p t v _ _ H.place (isChar (M.char.mul M'.char.star) y)).1 ε hε, ← c, g, g']
  rfl
theorem limit [Footing] (h : M ∈ limitModels t L R n) (h' : M' ∈ limitModels t L R m) : Keeps ε le M M' := fun β w a e y E s => by
  obtain ⟨ι, U, N, N', d, b, b'⟩ := derived_pair h h'
  choose β' w' c _ E' using fun i => H.coherent₀ n m le _ (d i).1 _ (d i).2
  choose e' _ s' using fun i => exists_sign (N' i).toSpace
  obtain ⟨_, z, z', _, _, F, lz, lw, k⟩ := s_limitEquation L n m le ι U _ _ β' w' c _ _ E' b.1 b'.1
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using CoherentFamilyUniqueness.unique E F
  have C := s_constants H.place hε _ ι U _ _ (fun i => isChar ((N i).char.mul (N' i).char.star) y) (isChar (M.char.mul M'.char.star) y)
    ((tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.1 (b.2.1.mul b'.2.1.star) (up x)).mul_const _) (by
      filter_upwards [b.2.2, b'.2.2] with i h h' g hg
      simp [@h (up g) hg, @h' (up g) hg])
  rw [Deligne.factor, onWeil_extend]
  refine tendsto_nhds_unique (lw.mul_const _) ((((sign_limit b'.1 s' s).pow _).mul (((continuous_subtype_val.tendsto _).comp C).mul
    (monodromy_limit lz (k.mono fun _ => And.right) _ _))).congr' (k.mono fun i j => ?_))
  simpa only [Deligne.factor, onWeil_extend, j.1] using! (cusp H hε le (d i).1 (d i).2 _ _ _ _ y (E' i) (s' i)).symm
end EpsilonFactorSign

open EpsilonFactorSign in
theorem s_epsilon [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : Built L R par) {ε : Deligne.Constants} (hε : Deligne.IsDeligneLanglands ε) : St_epsilon ε par := by
  intro n m le π π' μ ψ ϖ hs hϖ h h'
  obtain ⟨M, a, M', a', -, b, b', c, d⟩ := hpar.byLimits.data_eq H h h'
  obtain ⟨β, w, k, r, f⟩ := H.coherent₁ n m le M a M' a'
  obtain ⟨-, rfl, S⟩ := H.standard hs hϖ
  obtain ⟨e, s⟩ := π'.schur (f := π'.ρ (-1)) fun g x => by rw [← rep_mul, ← rep_mul, neg_one_mul, mul_neg_one]
  replace s : π'.ρ (-1) = e • 1 := LinearMap.ext s
  obtain ⟨_, e0, s'⟩ := exists_sign M'.toSpace
  obtain rfl := sign_unique (sign_of c s) s'
  replace e0 := pow_ne_zero (n - 1) e0
  have l := limit H hε le a a' β w k e
  rw [b, b', star_star] at r l
  refine ⟨e, β, fun s => (e ^ (n - 1))⁻¹ * (w * ((q v ^ k : ℝ) : ℂ) ^ (1 / 2 - s)), ?_, s, r, fun y => (inv_mul_eq_iff_eq_mul₀ e0).2 (l y f s'), (S ..).2 ?_⟩
  · simp only [Zeta.eps_eq, ← mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · simpa only [d, mul_inv_cancel_left₀ e0] using f.2.2

end GeneralLinearForms.LocalBijection
