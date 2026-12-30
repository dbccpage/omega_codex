import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.TateGaussSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.InducedClassFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.IntermediateWeilGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)


namespace HeckeCharacterForms
open GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ ArtinMapAndLocalConstantLaws RankOneGammaFactors
open GeneralLinearForms.WhittakerExponentBound (ind)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {R : Family} {χ : (Ad E)ˣ →* ℂ} {u : Pl E}

def form (h : IsChar χ) : Form E := ⟨1, one_pos, _, (ideleClassCharacterIsCuspForm_holds E χ h).1⟩
theorem eigen (h : IsChar χ) : Eigen (form h) := TateLocalConstants.eigen h _
theorem ok (h : IsChar χ) : GoodFieldModel.IsGoodFieldOrRankOne (FunctorialLifts₂.sat (form h)) := .inr ((eigen h).mono fun _ s => (FunctorialLifts₂.HasSatakeParameterAt.sat s).1)
theorem one : IsChar (1 : (Ad E)ˣ →* ℂ) := ⟨continuous_const, fun _ => norm_one, fun _ => rfl⟩
theorem sat_of (h : IsChar χ) (e : ∀ x, cu χ u x = 1) : Sat u (form h).φ {1} := (ideleClassCharacterIsCuspForm_holds E χ h).2 u 1 fun x j _ => (e x).trans (_root_.one_zpow j).symm
theorem sat_one : FunctorialLifts₂.sat (form one) = (ch 1 : Sys E) := funext fun _ => FunctorialLifts₂.sat_eq (sat_of one fun _ => rfl)
theorem under [Algebra K E] {s : E →+* PadicAlgCl p} (hs : PlaceOf s u) {t} (ht : s.comp (algebraMap K E) = t) : PlaceOf t (u.under (𝓞 K)) := ht ▸ fun _ => hs _

def less (R : Family) (h : IsChar χ) (s : E →+* PadicAlgCl p) (w : WeilGroup p) : ℂ := R s (FunctorialLifts₂.sat (form h)) (w, 1) - R s (FunctorialLifts₂.sat (form one)) (w, 1)

variable (L : Laws R) (h : IsChar χ)
include L

theorem less_eq {s : E →+* PadicAlgCl p} {a} (ha : IsArtinMap s u a) (w : Weil s) : less R h s w = cu χ u (a w) - 1 := by
  have := s_Ra_adelesLocallyCompact E
  obtain ⟨a', g, -⟩ := (s_artin E R p s u L ha.1).1
  obtain rfl := (s_unique E R p s u L ha.1 a' g a).1 ha
  have k {χ} (h : IsChar χ) : R s (FunctorialLifts₂.sat (form h)) (w, 1) = cu χ u (a w) := by
    rw [(LocalArtinMap₄.lawsAt L s).congr _ _ (weaklyAutomorphic_system_of_isChar h) (LocalArtinMap₄.ok χ) ((TateLocalConstants.sat_ae h).mono fun v ⟨z, x, y⟩ => by rw [FunctorialLifts₂.sat_eq (g := form h) x, system_eq y])]
    exact g χ w 1 h
  rw [less, k, k]; rfl

theorem less_zero {s : E →+* PadicAlgCl p} (hs : PlaceOf s u) {w} (m : (w, 1) ∈ CompletionLanglandsSubgroup s) (e : w = 1 ∨ ∀ x, cu χ u x = 1) : less R h s w = 0 := by
  have := s_Ra_adelesLocallyCompact E
  obtain ⟨a, g, -⟩ := (s_artin E R p s u L hs).1
  rw [less_eq L h (LocalArtinMap₄.isArtinMap L hs g) ⟨w, m⟩, sub_eq_zero]
  obtain rfl | e := e
  · rw [show a ⟨1, m⟩ = 1 from map_one a, cu, show blockScalarDiagonal 1 1 = (1 : GL (Fin 1) (kv u)) from Units.ext (by simp [JacquetLanglandsSteinberg.scalarUnit_val_eq_smul_one]), map_one, map_one, map_one]
  · exact e _

variable [Algebra K E] (k : GoodField K)
include k

theorem exists_sum : ∃ Y : RealIsobaricSum K, Has Y (ind E (FunctorialLifts₂.sat (form h))) :=
  ((api K).full _ (((L.2.choose_spec K).1 k).1.induction E _ (weaklyAutomorphic_satake_of_eigen (eigen h)) (ok h)).1).imp fun _ a => a.1

theorem sub_eq (t : K →+* PadicAlgCl p) (w : Weil t) : onWeil t (R t (ind E (FunctorialLifts₂.sat (form h))) - R t (ind E (FunctorialLifts₂.sat (form one)))) w =
    ∑ s : E →+* PadicAlgCl p with s.comp (algebraMap K E) = t ∧ (w.1, 1) ∈ CompletionLanglandsSubgroup s, less R h s w := by
  have i {χ} (h : IsChar χ) := (((L.2.choose_spec K).1 k).1.induction E _ (weaklyAutomorphic_satake_of_eigen (eigen h)) (ok h)).2.1 p t (w, 1) w.2
  exact (congrArg₂ (· - ·) (i h) (i one)).trans (Finset.sum_sub_distrib ..).symm

theorem sub_eq_induce {s : E →+* PadicAlgCl p} {a} (ha : IsArtinMap s u a) (e : ∀ u' ≠ u, u'.under (𝓞 K) = u.under (𝓞 K) → ∀ x, cu χ u' x = 1) {t} (ht : s.comp (algebraMap K E) = t) :
    onWeil t (R t (ind E (FunctorialLifts₂.sat (form h))) - R t (ind E (FunctorialLifts₂.sat (form one)))) = induce s t fun w => cu χ u (a w) - 1 := funext fun w => by
  have := WeilGroupSubfields.finiteIndex s
  rw [sub_eq L h k, ← funext (less_eq L h ha), induce, (s_induce (Weil t) _).orbit _ s (fun y w => less R h y w) w (Subgroup.ext fun g => EmbeddingsAndPlaces₂.mem_embeddingStabilizer_iff_smul_eq (t := s) (g := (g.1, 1))) fun g y x _ => by
    have m {χ} (h : IsChar χ) := (LocalArtinMap₄.lawsAt L y).moved _ (g, 1) (x, 1) (weaklyAutomorphic_satake_of_eigen (eigen h)) (ok h)
    simp only [Prod.mk_mul_mk, Prod.inv_mk, mul_one, inv_one] at m
    exact congrArg₂ (· - ·) (m h) (m one)]
  refine (finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun y => and_congr_left fun n => ?_)).symm
  rw [Finset.coe_filter, Set.mem_ofPred, EmbeddingsAndPlaces₂.mem_embeddingStabilizer_iff_smul_eq]
  refine ⟨fun ⟨⟨g, a⟩, b⟩ => ⟨Finset.mem_univ _, a ▸ RingHom.ext fun x => ?_, b⟩, fun ⟨_, a, b⟩ => ⟨?_, b⟩⟩
  · subst ht; exact WeilGroupSubfields.mem_weil.1 g.2 x
  · obtain ⟨u', hu⟩ := PlaceOfEmbedding₆.place y
    obtain rfl : u' = u := by_contra fun d => n (less_zero L h hu (EmbeddingsAndPlaces₂.mem_embeddingStabilizer_iff_smul_eq.2 b) (.inr (e u' d (WeilGroupSubfields.place_unique (under hu a) (under ha.1 ht)))))
    obtain ⟨g, rfl⟩ := WeilGroupSubfields.conjugate ha.1 hu
    exact ⟨⟨g, WeilGroupSubfields.mem_weil.2 fun x => by subst ht; exact RingHom.congr_fun a x⟩, rfl⟩

omit L k in
theorem plain_eq [Footing] [AdeleTopologyProperties K] {Y : RealIsobaricSum K} (hY : Has Y (ind E (FunctorialLifts₂.sat (form h)))) (v) : plain v Y = root Y v := by
  have := s_Ra_adelesLocallyCompact E
  have roots u : ∀ z ∈ (lr (FunctorialLifts₂.sat (form h)) u).bind (Polynomial.nthRoots (u.asIdeal.inertiaDeg (𝓞 K))), ‖z‖ = 1 := fun z m => by
    obtain ⟨y, a, b⟩ := Multiset.mem_bind.1 m
    have n := ((numberFieldPlaces_aux_holds K E).2.2 u).1
    have := norm_lr (eigen h) rfl y a
    rwa [← (Polynomial.mem_nthRoots n).1 b, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) n.ne'] at this
  rw [plain, systemOf, ← (api K).congr _ _ (members hY).2, GoodFieldModel.s_lrInd K E (form h) (Set.Finite.toFinset (eigen h)) _ (fun u m => FunctorialLifts₂.HasSatakeParameterAt.sat (not_not.1 (mt (Set.Finite.mem_toFinset (eigen h)).2 m))) ((api K).sat _ _ hY).1,
    monodromy, Multiset.prod_eq_one, div_one]
  exact Multiset.forall_mem_map_iff.2 fun z m => by
    simp [finsum_mem_induction (fun β : Multiset ℂ => ∀ z ∈ β, ‖z‖ = 1) (by simp) (fun _ _ a b z m => (Multiset.mem_add.1 m).elim (a z) (b z)) (fun u _ => roots u) z m]

end HeckeCharacterForms
open HeckeCharacterForms GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂

theorem s_isolated [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_isolated K := by
  intro k R p t v L hv dep P z f hz
  have := s_Ra_adelesLocallyCompact P.E
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨tw, -, st⟩ := InducedSystems.towerTransitivity_holds ℚ K P.E
  obtain rfl : P.u.under (𝓞 K) = v := WeilGroupSubfields.place_unique (under P.artin.1 P.lies) hv
  set w := P.u.under (𝓞 ℚ)
  obtain ⟨S, hS⟩ := LocalRootsTwistInduction.fib (K := P.E) w
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) w
  obtain ⟨ψ, -, a, b⟩ := LocalArtinMap₄.grunwald_one S f
  have h := WeilForms.Hecke.isChar ψ
  replace a x : cu _ P.u x = P.ξ x := a ▸ LocalArtinMap₄.cu_eta_eq_loc ψ x
  replace b u (n : u ≠ P.u) (m : u.under (𝓞 ℚ) = w) x : cu _ u x = 1 := (LocalArtinMap₄.cu_eta_eq_loc ψ x).trans (by rw [b u (hS.le m) n]; rfl)
  obtain ⟨Y, hY⟩ := exists_sum L h k
  obtain ⟨Y₀, hY₀⟩ := exists_sum L (one (E := P.E)) k
  refine ⟨Y, _, Y₀, _, hY, hY₀, ?_, ?_⟩
  · rw [sub_eq_induce L h k P.artin (fun u n m => b u n (by rw [← (tw u).1, m, (tw _).1])) P.lies]
    simp only [a, Piece.char]
  obtain ⟨F, hF⟩ := exists_sum L h GoodFieldModel.goodField_rat
  obtain ⟨F₀, hF₀⟩ := exists_sum L (one (E := P.E)) GoodFieldModel.goodField_rat
  obtain ⟨G, hG⟩ := exists_sum L (one (E := K)) GoodFieldModel.goodField_rat
  obtain ⟨A, -, i⟩ := ((L.2.choose_spec K).1 k).2
  have rk : Y.rank = Y₀.rank := by
    have := (sub_eq L h k t 1).trans (Finset.sum_eq_zero fun s m => less_zero L h (PlaceOfEmbedding₆.place s).choose_spec (one_mem _) (.inl rfl))
    exact_mod_cast (L.1 K p t _ _ hY (.inl k)).1.map_one.symm.trans ((sub_eq_zero.1 this).trans (L.1 K p t _ _ hY₀ (.inl k)).1.map_one)
  have i₁ := (i Y _ F G hY (by convert hF; exact st _) (sat_one (E := K) ▸ hG) w).2
  have i₀ := (i Y₀ _ F₀ G hY₀ (by convert hF₀; exact st _) (sat_one (E := K) ▸ hG) w).2
  have j := (s_rankOne P.E _ (eigen h) rfl).2.2 F F₀ w hF (sat_one (E := P.E) ▸ hF₀)
  obtain ⟨d, hd, -⟩ := Loc.dif (K := P.E)
  have n₀ v := Loc.n0 (ind.norm_root A.2.1.loc hY₀ v)
  rw [hS, finprod_mem_coe_finset, Finset.prod_eq_single_of_mem P.u (hS.le rfl) fun u m n => by
    simp [RankOneGammaFactors.unramified (eigen h) rfl (sat_of h (b u n (hS.ge m))) hd], ← div_div_div_cancel_right₀ (pow_ne_zero Y.rank (Loc.n0 (ind.norm_root ((L.2.choose_spec ℚ).1 GoodFieldModel.goodField_rat).2.1.2.1.loc hG w))),
    ← i₁, rk, ← i₀, hT, finprod_mem_coe_finset, finprod_mem_coe_finset, ← Finset.prod_div_distrib, Finset.prod_eq_single_of_mem _ (hT.le (tw _).1) fun v m n => ?_] at j
  · rw [plain_eq h hY, plain_eq one hY₀, ((s_tate _ _ _).2 z hz).2.1 _ (form h).cusp h a]
    exact (div_eq_iff (n₀ _)).1 j.symm
  obtain ⟨p', t', hv'⟩ := (L.2.choose_spec K).2.1 v
  rw [div_eq_one_iff_eq (n₀ v), ← plain_eq h hY, ← plain_eq one hY₀]
  refine dep p' t' v _ _ _ _ hv' hY hY₀ (funext fun g => sub_eq_zero.1 ((sub_eq L h k t' g).trans (Finset.sum_eq_zero fun s ms => ?_)))
  obtain ⟨u, hu⟩ := PlaceOfEmbedding₆.place s
  obtain ⟨-, rfl, ms⟩ := Finset.mem_filter.1 ms
  obtain rfl : u.under (𝓞 K) = v := WeilGroupSubfields.place_unique (under hu rfl) hv'
  exact less_zero L h hu ms (.inr (b u (fun e => n (e ▸ rfl)) ((tw u).1.symm.trans (hT.ge m))))

end GeneralLinearForms.Deligne
