import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Places
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.ConjugatePlaces
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Galois
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Euler
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Star
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')
open scoped PowerSeries ArtinAllFields.EF.MC.Det
variable (B : Base p) (t : Bool) [B.Over K.G] {ι R R' R'' G : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing R'] [IsCNL R'] [CommRing R''] [IsCNL R''] [CommGroup G] [TopologicalSpace G]
  (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {x' : ℕ → MatRep K.G ι R} {X : K.Lev} (f : R →+* R') [IsLocalHom f]

theorem measureRingMap_inc_eq_inc_mapCoeff (u) : measureRingMap f (inc R G u) = inc R' G (mapCoeff G (PowerSeries.map f) u) := by
  simp only [measureRingMap, inc, mapCoeff_mapCoeff]; congr 2; exact RingHom.ext (𝕆.map_of f)

theorem measureRingMap_measureRingMap_of_comp_eq (g : R' →+* R'') [IsLocalHom g] (h : R →+* R'') [IsLocalHom h] (e : g.comp f = h) (u : 𝔸 R G) : measureRingMap g (measureRingMap f u) = measureRingMap h u := by
  subst e; simp only [measureRingMap, mapCoeff_mapCoeff]; congr 2; exact RingHom.ext (𝕆.map_map f g)

theorem sim_map {N} {a b : 𝔸 R G} (h : Sim N a b) : Sim N (measureRingMap f a) (measureRingMap f b) := by
  obtain ⟨u, c, hu, hc, s, rfl⟩ := h
  refine ⟨_, _, hu.map (mapCoeff G (PowerSeries.map f)), hc.map (measureRingMap f), fun U q n => s U q fun e => n ?_, by rw [map_mul, map_mul, measureRingMap_inc_eq_inc_mapCoeff]⟩
  simp [measureRingMap, e]

theorem inc_const (r : R) : inc R G (algebraMap R _ r) = algebraMap (𝕆 R) _ (algebraMap R _ r) := by
  rw [IsScalarTower.algebraMap_apply R R⟦X⟧ (𝕀 R G), inc, mapCoeff_algebraMap]; exact congrArg _ (𝕆.of_C r)

theorem small_utw_of_small (h : MC.Small S x) : MC.Small S (universalTwist K.ε S.toCl.toMonoidHom x) := ⟨h.isRep_universalTwist₂, fun g i k u => h.one g i k (by
  have o (a : Multiplicative ℤ_[p]) : PowerSeries.constantCoeff (onePow R a).1 = 1 := by simpa using Det.coeff_onePow (R := R) a 0
  simpa [Det.universalTwist_apply, Det.taut, o, Matrix.one_apply] using (u.map (aug R⟦X⟧ S.LevelClassGroup)).map PowerSeries.constantCoeff), h.tame⟩

theorem mk_const {a : ℕ → R} {b : R} (h : ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, a m - b ∈ maximalIdeal R ^ e) : UltraRing.mk a = algebraMap R _ b := by
  rw [UltraRing.algebraMap_eq, ← sub_eq_zero, ← map_sub]; exact UltraRing.mk_eq_zero.2 h

theorem utw_extZero_limit_eq_mapCoeff (lim : RepLim x' x) (s : ℕ → GQ) (i k) : meas hK st (fun m => (universalTwist K.ε (S' m).toCl.toMonoidHom (x' m)).extZero (ofAbsGaloisRat p (s m)) i k) =
    mapCoeff _ (algebraMap R⟦X⟧ (UltraRing R⟦X⟧)) ((universalTwist K.ε S.toCl.toMonoidHom x).extZero (ofSeq p s) i k) := by
  have ae := ae_iff.1 (ofSeq_mem hK (s := s))
  by_cases mem : ofSeq p s ∈ K.G
  swap
  · refine (meas_congr hK st _ 0 (ae.mono fun m e => ?_)).trans ?_
    · rw [MatRep.extZero_of_notMem _ (mt e.1 mem)]; rfl
    · simp [MatRep.extZero_of_notMem _ mem]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → K.G, ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) = g m :=
    Eventually.choice (r := fun m (g : K.G) => ofAbsGaloisRat p (s m) = g) (ae.mono fun m e => ⟨⟨_, e.2 mem⟩, rfl⟩)
  let χ (g : K.G) : R⟦X⟧ := (onePow R (unitLog₂ (K.ε g))).1
  have co : IsCont R⟦X⟧ χ := by
    have : IsLocalHom (aug R⟦X⟧ S.LevelClassGroup).toRingHom := ⟨fun x => (Iwasawa.isUnit_iff x).2⟩
    simpa [Det.universalTwist_apply, Det.taut] using ((Det.isRep_universalTwist (S := S) (x := (1 : MatRep K.G Unit R))
      ⟨PComplete.mem_maximalIdeal p R, .one, fun _ _ => rfl⟩ (.id _)).cont () ()).localHom (aug R⟦X⟧ S.LevelClassGroup).toRingHom
  have e₀ : toAbsoluteGalois p (ofSeq p s) = toAbsoluteGalois p (ulim g : K.G) := (toAbsGaloisRat_ofSeq s).trans (ulim_eq_of_tendsto
    (((((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val).tendsto _).comp (tendsto_ultralimit g)).congr' (hg.mono fun m e => by simp [← e])))
  have e₁ : UltraRing.mk (fun m => χ (g m)) = algebraMap _ _ (χ ⟨_, mem⟩) := by
    rw [mk_const fun e => (tendsto_ultralimit g).eventually (isCont_self_iff.1 co e _)]
    simp only [χ, show K.ε ⟨_, mem⟩ = K.ε (ulim g) from congrArg (Cheb.padicCyclotomicCharacter₂ p) e₀]
  have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a h => by simpa using h.map PowerSeries.constantCoeff⟩
  have e₂ := mk_const fun e => (lim s i k e).mono fun m h => (congrArg (· ∈ _) (map_sub _ _ _)).mp (map_mem_pow (PowerSeries.C (R := R)) h)
  have al (a : ℕ → R⟦X⟧) : meas hK st (fun m => algebraMap R⟦X⟧ (𝕀 R _) (a m)) = algebraMap _ _ (UltraRing.mk a) := (fseq hK st).measure_algebraMap a
  have e₃ : meas hK st (fun m => of R⟦X⟧ ((S' m).toCl (g m))) = of _ (S.toCl ⟨_, mem⟩) :=
    (fseq hK st).measure_of ⟨s, mem, cl_of_mem mem, hg.mono fun m e => by rw [e]; exact cl_coe _⟩
  refine (meas_congr hK st _ ((fun m => of R⟦X⟧ ((S' m).toCl (g m))) * (fun m => algebraMap R⟦X⟧ (𝕀 R (S' m).LevelClassGroup) (χ (g m))) *
    fun m => algebraMap R⟦X⟧ (𝕀 R (S' m).LevelClassGroup) (PowerSeries.C ((x' m).extZero (ofAbsGaloisRat p (s m)) i k))) (hg.mono fun m e => ?_)).trans ?_
  · simp only [Pi.mul_apply, e, MatRep.extZero_of_mem _ (g m).2, Det.universalTwist_apply]; rfl
  · rw [map_mul, map_mul, al, al, e₁, e₂, e₃]
    simp only [MatRep.extZero_of_mem _ mem, Det.universalTwist_apply, Det.taut, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, mapCoeff_of, mapCoeff_algebraMap]; rfl

theorem inc_ser (u : 𝕀 R G) : inc _ G (mapCoeff G (ser (R := R)) (mapCoeff G (algebraMap R⟦X⟧ _) u)) = measureRingMap (algebraMap R (UltraRing R)) (inc R G u) := by
  rw [measureRingMap_inc_eq_inc_mapCoeff, mapCoeff_mapCoeff, ser_comp]

def cj (x : MatRep K.G ι R) (n : K.G) : MatRep K.G ι R := x.pull (MulAut.conj n).toMonoidHom

theorem conjRep_apply₄ (n g) : cj x n g = x (n * g * n⁻¹) := rfl

variable (x S) in
def Moves (v : B.PrimesAboveP K.K) (n : K.G) (M : Matrix (Half v × ι) (Half v × ι) (𝔸 R S.LevelClassGroup)) : Prop :=
  letI r := cpt (universalTwist K.ε S.toCl.toMonoidHom x) v
  letI d (i) := ((forms B t j v (cpt (cj x n) v) i).map (glob (wildLev K) S)).comp ((x n).map fun r => inc R S.LevelClassGroup (algebraMap R _ r))
  IsCond (inc R _) r d ∧ ∀ i, (d i).on (inc R _) r = ∑ k, M i k • ((forms B t j v (cpt x v) k).map (glob (wildLev K) S)).on (inc R _) r

variable (hx : MC.Small S x)
include hx

theorem moves_one (v) {n} (h : x n = 1) : Moves S B t j x v n 1 := by
  have e : cj x n = x := MonoidHom.ext fun g => by rw [conjRep_apply₄, map_mul, map_mul, h, show x n⁻¹ = 1 from (MonoidHom.ker x).inv_mem h, one_mul, mul_one]
  have o {A G : Type} [CommRing A] (c : Form G ι A) : c.comp (1 : Matrix ι ι A) = c := by
    simp [Form.comp, Matrix.one_apply, apply_ite (Finsupp.single _)]
  rw [Moves, e, h, Matrix.map_one _ (by simp) (by simp)]
  simp only [o]
  have k {A Z : Type} [CommRing A] (y : Half v × ι → Z → A) (i) : y i = ∑ k, (1 : Matrix (Half v × ι) (Half v × ι) A) i k • y k := by simp [Matrix.one_apply]
  exact ⟨(hx.isPos B t j v).1, k _⟩

theorem exists_moves (v n) : ∃ (M : _) (b : (𝔸 R (wildLev K).H)ˣ), Moves S B t j x v n M ∧ M.det = glob (wildLev K) S b.1 := by
  have hy : MC.Small S (cj x n) := ⟨⟨hx.isRep.p_mem, hx.isRep.cont.pull (IsTopologicalGroup.continuous_conj n),
    fun g m => (MonoidHom.normal_ker x).conj_mem g (hx.isRep.unr g m) n⟩, fun _ => hx.one _, hx.tame⟩
  have mem (g) : (B.loc K.K v.emb g).1 ∈ (B.place v.emb).D ⊓ K.G := ⟨B.mem_D.2 ⟨_, rfl⟩, (B.loc K.K v.emb g).2⟩
  obtain ⟨π, co, hπ⟩ : ∃ π : v.K.fixingSubgroup →* (wildLev K).H, Continuous π ∧ ∀ g : v.K.fixingSubgroup, (wildLev K).loc (B.place v.emb) (B.dec v.emb g) = π g :=
    ⟨((wildLev K).locHom _).toMonoidHom.comp ((K.G.subtype.comp (B.loc K.K v.emb).toMonoidHom).codRestrict _ mem),
      ((wildLev K).locHom _).continuous.comp ((B.loc K.K v.emb).continuous.subtype_val.subtype_mk _), fun _ => rfl⟩
  have pos : IsPos t ((algebraMap R (𝕀 R (wildLev K).H)).comp j) (inc R _) (universalTwist fixingCyclotomicCharacter π (cpt (cj x n) v)) (forms B t j v (cpt (cj x n) v)) := by
    simp only [forms, hπ, asHom_eq]
    exact Classical.epsilon_spec ((Det.atEdge hy v co).exists_pos _ _ _ K.odd (card_half v))
  have sc (r : MatRep v.K.fixingSubgroup ι R) (g) : universalTwist fixingCyclotomicCharacter π r g = Det.taut R fixingCyclotomicCharacter π g • (algebraMap R (𝕀 R (wildLev K).H)).mapMatrix (r g) :=
    Matrix.ext fun i k => Det.universalTwist_apply ..
  replace pos := pos_comp pos K.odd (Det.atEdge hy v co) (Det.atEdge hx v co) (X := (algebraMap R _).mapMatrix (x n)) (Y := (algebraMap R _).mapMatrix (x n⁻¹))
    (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) fun g => by
      rw [sc, sc, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← map_mul]
      simp only [cpt, MatRep.pull_apply, conjRep_apply₄, ← x.map_mul, inv_mul_cancel_right]
  let φ := S.art.comp ((wildLev K).mapH S le_rfl)
  have loc (P : Type) [CommRing P] [IsCNL P] [PComplete p P] : IsLocalHom (push P φ).toRingHom :=
    Det.isLocal (p := p) (fun g => by simpa using Det.of_sub (p := p) (R := P) (φ g)) fun r u => by simpa using u.map (aug P _)
  have hφ (g) : φ (π g) = S.toCl (B.loc K.K v.emb g) := hπ g ▸
    (congrArg S.art ((wildLev K).levelNormHom_loc S le_rfl (B.place_mem _) (mem g).2)).trans (S.artin_loc (S.isLevel.pPlaces_subset (B.place_mem _)) _ (mem g).1)
  obtain ⟨c, M, b, e, k⟩ := exists_change pos K.odd _ (loc R⟦X⟧) (glob (wildLev K) S) (loc (𝕆 R)) (f' := inc R S.LevelClassGroup) (push_mapCoeff _ _)
    (hx.atEdge B v) (hx.isPos B t j v)
    (MonoidHom.ext fun g => Matrix.ext fun i k => by rw [Det.cpt_utw_eq_utw_cpt]; simp [Det.universalTwist_apply, Det.taut, hφ])
    (RingHom.ext fun r => ((push R⟦X⟧ φ).restrictScalars R).commutes (j r))
  have m : (((algebraMap R _).mapMatrix (x n)).map (inc R _)).map (glob (wildLev K) S) = (x n).map fun r => inc R S.LevelClassGroup (algebraMap R _ r) :=
    Matrix.ext fun i k => by simp only [RingHom.mapMatrix_apply, Matrix.map_apply, inc_const]; exact (push (𝕆 R) φ).commutes _
  simp only [CohomologyPosition.Fn.map_comp, m] at c k
  exact ⟨M, b, ⟨c, k⟩, e⟩

omit hx in
theorem app_map {A A' : Type} [CommRing A] [CommRing A'] (a : A →+* A') (c : Conds B K ι A) (Δ) :
    C.Gal.app Δ (c.map a).glue = ∑ g ∈ Fintype.piFinset fun i => (c.glue i).support, (∏ i, a (c.glue i (g i))) * Δ g := by
  rw [show (c.map a).glue = fun i => (c.glue i).map a from funext fun i => (CohomologyPosition.Fn.map_push ..).symm]
  exact C.Gal.app_eq_sum Δ _ fun _ => Finsupp.support_mapRange

variable (hx' : ∀ᶠ m in NatHyperfilter, MC.Small (S' m) (x' m)) (lim : RepLim x' x)
include hK st hx' lim

theorem lim_euler (tt : Stages T T') : IsLim (fun m => euler (x' m) (S' m) (T' m)) (euler (x.base (UltraRing R)) S T) := by
  have := lim_inc hK st fun m => eul (universalTwist K.ε (S' m).toCl.toMonoidHom (x' m)) (S' m) (T' m)
  rw [iwasawaUltralimitHom, RingHom.comp_apply, eul_lim hK st tt _ (meas_congr hK st) _ hx.isRep_universalTwist₂ (hx'.mono fun _ h => h.isRep_universalTwist₂) (utw_extZero_limit_eq_mapCoeff hK st lim), mapCoeff_mapCoeff, ser_comp] at this
  refine (congrArg (fun a => IsLim _ (inc _ _ a)) ?_).mp this
  simp only [eul, map_prod, RingHom.map_det, map_sub, map_one]
  refine Finset.prod_congr rfl fun v _ => congrArg (fun a => Matrix.det (1 - a)) (Matrix.ext fun i k => ?_)
  simp [Det.universalTwist_apply, Det.taut, Det.map_onePow]

theorem lim_Xi (same : ∀ᶠ m in NatHyperfilter, ∀ (v : B.PrimesAboveP K.K) g, x' m (B.loc K.K v.emb g) = x (std hK (B.loc K.K v.emb g))) (N : Submonoid (𝔸 R S.LevelClassGroup))
    (H : ∀ v n, std hK n = 1 → ∃ M, Moves S B t j x v n M ∧ M.det ∈ N) : ∃ b ∈ N, ∃ u, IsUnit u ∧
    IsLim (fun m => Xi B t j (x' m) (S' m)) (inc (UltraRing R) S.LevelClassGroup u * measureRingMap (algebraMap R (UltraRing R)) (b * Xi B t j x S)) := by
  choose n o hn using fun v : B.PrimesAboveP K.K => exists_conj hK ⟨p, B.place_mem v.emb⟩
  replace hn (v : B.PrimesAboveP K.K) (g) := hn v (B.loc K.K v.emb g) (B.mem_D.2 ⟨_, rfl⟩)
  choose M hM mem using fun v => H v _ (o v)
  let c : Conds B K ι (𝔸 R (wildLev K).H) := fun v => forms B t j v (cpt (cj x (n v)) v)
  obtain ⟨Δ, Δ', u, hu, k, k', e⟩ := exists_isGal_lim hK st (small_utw_of_small hx) (hx'.mono fun _ h => small_utw_of_small h) (utw_extZero_limit_eq_mapCoeff hK st lim)
    (Fintype.piFinset fun i => (c.glue i).support)
  obtain ⟨w, hw⟩ := xi_conj (f := inc R _) k (std hK) n hn (c.map (glob (wildLev K) S)) hx.isRep_universalTwist₂ hx.tame (fun v => (hx.atEdge B v).regular)
    (c₀ := Conds.map (B := B) (glob (wildLev K) S) fun v => forms B t j v (cpt x v)) (fun v => (hx.isPos B t j v).cycle)
    (fun v => (Det.taut R K.ε S.toCl.toMonoidHom).toHomUnits (n v)) (fun v => (x (n v)).map fun r => inc R S.LevelClassGroup (algebraMap R _ r))
    (fun v => Matrix.ext fun i k => by rw [Matrix.map_apply, Det.universalTwist_apply, map_mul]; rfl) (fun v => (hM v).1.cycle) M fun v => (hM v).2
  have stage : ∀ᶠ m in NatHyperfilter, ∃ y : (𝕀 R (S' m).LevelClassGroup)ˣ, inc R _ y.1 * C.Gal.app (inc R _ ∘ Δ' m) (c.map (glob (wildLev K) (S' m))).glue = Xi B t j (x' m) (S' m) := by
    filter_upwards [same, hx', k'] with m e h k
    obtain ⟨y, hy⟩ := k.eq_xi h.isRep_universalTwist₂ h.tame
    have : c = fun v => forms B t j v (cpt (x' m) v) := funext fun v => congrArg (forms B t j v) (MonoidHom.ext fun g => ((e v g).trans (congrArg x (hn v g))).symm)
    refine ⟨y⁻¹, ?_⟩
    rw [this, hy _ _ _ (by exact fun v => (h.isPos B t j v).cycle), ← mul_assoc, ← map_mul, y.inv_mul, map_one, one_mul, Xi]
  obtain ⟨y, hy⟩ := Filter.skolem.1 stage
  have L : IsLim (fun m => C.Gal.app (inc R _ ∘ Δ' m) (c.map (glob (wildLev K) (S' m))).glue)
      (inc _ S.LevelClassGroup (mapCoeff _ (ser (R := R)) u) * measureRingMap (algebraMap R (UltraRing R)) (inc R _ w.1 * ((∏ v, (M v).det) * Xi B t j x S))) := by
    rw [Xi, ← hw]
    simp only [app_map, map_sum, Finset.mul_sum, map_mul, map_prod]
    refine lim_sum hK st _ fun g m => ?_
    rw [mul_left_comm, ← inc_ser, ← map_mul, ← map_mul, ← e g m]
    exact lim_mul hK st (lim_prod hK st _ fun _ => lim_glob hK st (X := wildLev K) (fun _ h => ⟨p, h⟩) S.isLevel.pPlaces_subset _) (lim_inc hK st _)
  refine ⟨_, prod_mem (t := .univ) fun v _ => mem v, _, (((isUnit_iwasawaUltralimitHom_iff hK st _).2 (.of_forall fun m => (y m).isUnit)).mul (hu.map (mapCoeff _ ser))).mul
    (w.isUnit.map (mapCoeff _ (PowerSeries.map (algebraMap R (UltraRing R))))), ?_⟩
  simpa only [map_mul, measureRingMap_inc_eq_inc_mapCoeff, mul_assoc] using lim_congr hK st (lim_mul hK st (lim_inc hK st fun m => (y m).1) L) hy

theorem lim_Xi_sim {e : ℕ} (nil : maximalIdeal R ^ e = ⊥) : ∃ a, IsLim (fun m => Xi B t j (x' m) (S' m)) a ∧
    Sim (localIn S.toCl (wildLev K).set) a (measureRingMap (algebraMap R (UltraRing R)) (Xi B t j x S)) := by
  obtain ⟨_, ⟨b, hb : IsUnit b, rfl⟩, u, hu, l⟩ := lim_Xi hK st B t j hx hx' lim
    (eventually_all.2 fun v => (rep_const hK st nil hx hx' lim ⟨p, B.place_mem v.emb⟩).mono fun m h g => h _ (B.mem_D.2 ⟨_, rfl⟩))
    ((IsUnit.submonoid _).map (glob (R := R) (wildLev K) S)) fun v n _ => let ⟨M, b, h, e⟩ := exists_moves B t j hx v n; ⟨M, h, b, b.isUnit, e.symm⟩
  refine ⟨_, l, u, _, hu, (hb.map (measureRingMap (algebraMap R (UltraRing R)))).map (glob _ S), supp_glob S.isLevel.pPlaces_subset _, ?_⟩
  rw [map_mul, mul_assoc, show glob _ S (measureRingMap (algebraMap R (UltraRing R)) b) = measureRingMap _ (glob _ S b) from push_mapCoeff ..]

omit hK st hx hx' lim in
theorem local_le {Q} {U : OpenSubgroup S.LevelClassGroup} (h : IsKer X.set Q U) : localIn S.toCl (wildLev K).set ≤ U.toSubgroup :=
  iSup₂_le fun w m => Subgroup.map_le_iff_le_comap.2 fun g d => (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1 (h.tame.1 w (X.isLevel.pPlaces_subset m) g d)

omit hK st hx' lim in
theorem sim_Xi [PComplete p R'] : Sim (localIn S.toCl (wildLev K).set) (measureRingMap f (Xi B t j x S)) (Xi B t (f.comp j) (x.map f) S) := by
  obtain ⟨b, hb, h⟩ := Xi_map B t j (X := wildLev K) hx S.isLevel.pPlaces_subset f
  obtain ⟨u, hu, e⟩ := h S le_rfl
  exact ⟨u, _, hu, hb.map (glob _ S), supp_glob S.isLevel.pPlaces_subset b, e⟩

theorem star_nil {a' : ∀ m, 𝔸 R (S' m).LevelClassGroup} {a} (h : IsLim a' a) (hX : ∀ w ∈ X, w.IsFixed) (tt : Stages T T') {e : ℕ} (nil : maximalIdeal R' ^ e = ⊥)
    (H : ∀ᶠ m in NatHyperfilter, ∀ U, IsKer X.set (T' m).set U → MC.Star (maximalIdeal R ^ e) U (a' m) (Xi B t j (x' m) _)) {U : OpenSubgroup S.LevelClassGroup} (hU : IsKer X.set T.set U) :
    MC.Star ⊥ U (measureRingMap (UltraRing.map f) a) (measureRingMap (UltraRing.map f) (measureRingMap (algebraMap R _) (Xi B t j x S))) := by
  have : PComplete p R' := .of_mem (maximalIdeal _) (by simpa using map_nonunit f _ (PComplete.mem_maximalIdeal p R))
  obtain ⟨b, l, s⟩ := lim_Xi_sim hK st B t (f.comp j) (x' := fun m => (x' m).map f) (hx.map f) (hx'.mono fun _ h => h.map f) (fun s i k e =>
    (lim s i k e).mono fun m h => by
      have (x : MatRep K.G ι R) (g) : (x.map f).extZero g i k = f (x.extZero g i k) := by unfold MatRep.extZero; split_ifs <;> simp
      simpa only [this, map_sub] using map_mem_pow f h) nil
  have k := lim_star hK st (lim_map hK st h f) l (test hK st U) QuotientGroup.mk_surjective (by
    filter_upwards [H, isKer_stage hK st hX tt hU, hx'] with m H k h
    have := (H _ k).map f
    rw [(Ideal.map_eq_bot_iff_le_ker (I := maximalIdeal R ^ e) f).2 fun _ m => nil.le (map_mem_pow f m)] at this
    exact this.congr (local_le k) ((sim_equivalence _).refl _) ((sim_equivalence _).symm (sim_Xi B t j f h)))
  rw [show openKernel (test hK st U).F = U from SetLike.ext fun x => (test_ker hK st U x).symm] at k
  refine k.congr (local_le hU) ((sim_equivalence _).refl _) ((sim_equivalence _).trans ?_ ((sim_equivalence _).symm s))
  rw [measureRingMap_measureRingMap_of_comp_eq _ _ ((algebraMap R' (UltraRing R')).comp f) (by ext; simp [UltraRing.algebraMap_eq]), ← measureRingMap_measureRingMap_of_comp_eq f (algebraMap R' (UltraRing R')) _ rfl]
  exact sim_map _ (sim_Xi B t j f hx)

end ArtinAllFields.EF.MC.DeterminantLimit
