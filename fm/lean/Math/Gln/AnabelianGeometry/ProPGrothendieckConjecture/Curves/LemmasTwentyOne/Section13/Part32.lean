import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su cu)
open ProPGrothendieck.CurveTowers.T.B (Lw CuspRelationOverLayer conj_mem_normal_closure_powers lt_cl)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {y : T.KK}
section
variable {I : Type} {U : OpenSubgroup Y.Q} (x : I → U.toSubgroup) (n : I → ℕ)
theorem kx_le_of_isClosed_of_conj_pow_mem {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) (h : ∀ i, ∀ u ∈ U, u * (x i).1 ^ n i * u⁻¹ ∈ H) : Kx x n ≤ H := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 fun g hg => ?_)) c
  obtain ⟨_, ⟨i, rfl⟩, o⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨u, rfl⟩ := isConj_iff.1 o
  exact h i u u.2
theorem generator_pow_mem_powersSubgroup (i : I) : (x i).1 ^ n i ∈ Kx x n := Subgroup.le_topologicalClosure _ ⟨_, Subgroup.subset_normalClosure ⟨i, rfl⟩, rfl⟩
theorem powersSubgroup_le_of_dvd {n' : I → ℕ} (h : ∀ i, n' i ∣ n i) : Kx x n ≤ Kx x n' := kx_le_of_isClosed_of_conj_pow_mem x n (lt_cl _ _) fun i u hu => conj_mem_normal_closure_powers _ _ hu (by
  obtain ⟨c, e⟩ := h i
  rw [e, pow_mul]
  exact pow_mem (generator_pow_mem_powersSubgroup x n' i) c)
end
variable (y) in
def towerAuxiliarySubgroup : Subgroup Y.Q := (MulAction.stabilizer (RingAut T.KK) y).comap T.af
theorem isClosed_towerAuxiliarySubgroup : IsClosed (towerAuxiliarySubgroup y : Set Y.Q) := Subgroup.isClosed_of_isOpen _ (T.lin.2 y)
theorem exists_rootOfUnity_smul_of_pow_mem_fixed {W : Subgroup Y.Q} (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af W) {d : Y.Q} (hd : d ∈ W) : ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y := by
  have e : (T.af d y / y) ^ p = 1 := by rw [div_pow, ← map_pow, tower_mem_fixedField_iff₂.1 h d hd, div_self (pow_ne_zero _ y0)]
  obtain ⟨c, hc⟩ := cs_of_pow_eq_one hp.1.ne_zero e
  refine ⟨c, (algebraMap _ T.KK).injective (by rw [map_pow, ← hc, e, map_one]), ?_⟩
  rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ y0]
section
variable (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hζ
theorem exists_km_of_continuous_openSubgroup (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) (ce : Continuous e) (m : ℕ) : ∃ y, Km T ζ e m y := by
  have z (n) := (hζ n).1.pow_eq_one
  refine exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_
  convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
  exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
theorem pow_mem_fixed_and_mem_towerAuxiliarySubgroup {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {m : ℕ} (h : Km T ζ e m y) :
    y ^ p ^ m ∈ fx (Qb p) T.af O ∧ ∀ d : O, (p : ℤ_[p]) ^ m ∣ (e d).toAdd → d.1 ∈ towerAuxiliarySubgroup y :=
  ⟨tower_mem_fixedField_iff₂.2 fun d hd => by rw [map_pow, h.2 ⟨d, hd⟩, smul_pow, pow_right_comm, (hζ m).1.pow_eq_one, one_pow, one_smul],
    fun d o => (h.2 d).trans (by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simpa using (pow_dvd_iff_toZModPow_eq_zero _ _).1 o), pow_zero, one_smul])⟩
theorem exists_padic_character_of_le_towerAuxiliarySubgroup (lt : M.CharactersLift₂) {U : OpenSubgroup Y.Q} {r} {x : Fin (r + 2) → U.toSubgroup} {s : U.toSubgroup →* Multiplicative ℤ_[p]} {n : Fin (r + 2) → ℕ} {k} {W : Subgroup Y.Q} (hW : W = CurveTowers.T.B.CharacterLevelSubgroup₂ s k)
    (fe : A.IsFreeProPOn₂ p x) (cs : Continuous s) (hn : ∀ i, s (x i) = 1 ∧ n i ≤ 1 ∨ s (x i) = ofAdd 1 ∧ n i = p ^ k) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af W) (o : Kx x n ≤ towerAuxiliarySubgroup y) :
    ∃ e : W →* Multiplicative ℤ_[p], ClassKillsSubgroup (Kx x n) e ∧ Km T ζ e 1 y := by
  subst hW
  have z := (hζ 1).1
  rw [pow_one] at z
  let g : Multiplicative (ZMod p) → T.KK := fun i => ζ 1 ^ i.toAdd.val • y
  have gi : Function.Injective g := fun i j h => ZMod.val_injective p (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (smul_left_injective _ y0 h))
  have ex : ∀ d : CurveTowers.T.B.CharacterLevelSubgroup₂ s k, ∃ i, g i = T.af d y := fun d => by
    obtain ⟨c, c1, hc⟩ := exists_rootOfUnity_smul_of_pow_mem_fixed y0 h d.2
    obtain ⟨i, hi, rfl⟩ := z.eq_pow_of_pow_eq_one c1
    exact ⟨ofAdd i, by rw [hc]; simp only [g, toAdd_ofAdd, ZMod.val_cast_of_lt hi]⟩
  choose f hf using ex
  obtain ⟨e, kl, he⟩ := lt p Y U r x s n k (MonoidHom.mk' f fun a b => gi (by
      rw [hf, Subgroup.coe_mul, tower_action_mul₂, ← hf b, tower_action_smul₂, ← hf a, smul_smul, ← pow_add]
      simp only [g, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ z.pow_eq_one, add_comm])) fe cs hn
    (IsLocallyConstant.desc _ g (by convert (isLocallyConstant_orbit_map₂ T.lin.2 y).comp_continuous (continuous_subtype_val (p := (· ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s k))) using 1; exact funext hf) gi)
    fun d hd => gi ((hf d).trans ((o hd).trans (by simp [g])))
  refine ⟨e, kl, y0, fun d => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (e d).toAdd)
  have : ((e d).toAdd.appr 1 : ZMod p) = (f d).toAdd := by
    have := congrArg PadicInt.toZMod hc
    rw [map_sub, he] at this
    exact (sub_eq_zero.1 (by simpa using this)).symm
  rw [← hf]
  simp only [g, ← this, ZMod.val_natCast, ← pow_eq_pow_mod _ z.pow_eq_one]
end
variable {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK} {t t' : Y.Q →* Multiplicative ℤ_[p]} (l : Lw S) {a : ℕ} {R R' : Set (ValuationSubring T.KK)}
abbrev conjugatePowersSubgroup (e : ℕ) (f : Fin l.ν → ℕ) : Subgroup Y.Q := Kx l.x (Fin.cons 0 (Fin.cons e f))
variable (T V) in
abbrev indexedValuationSubring (m : Fin (l.ν + 1)) : ValuationSubring T.KK := mv T (l.G m).2 (V (l.G m).1)
variable {l} {e k : ℕ} {f : Fin l.ν → ℕ}
theorem conjugatePowersSubgroup_le_of_conj_mem {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) (h : ∀ u ∈ l.U, u * (l.x 1).1 ^ e * u⁻¹ ∈ H) (h' : ∀ m, ∀ u ∈ l.U, u * cu S (l.G m.succ).1 (l.G m.succ).2 ^ f m * u⁻¹ ∈ H) : conjugatePowersSubgroup l e f ≤ H :=
  kx_le_of_isClosed_of_conj_pow_mem _ _ c (Fin.cases (fun u _ => by simp) (Fin.cases h fun m => by rw [l.cs.1]; exact h' m))
theorem generator_pow_mem_conjugatePowersSubgroup : (l.x 1).1 ^ e ∈ conjugatePowersSubgroup l e f := generator_pow_mem_powersSubgroup l.x _ (Fin.succ 0)
theorem conj_pow_mem_conjugatePowersSubgroup (m) : cu S (l.G m.succ).1 (l.G m.succ).2 ^ f m ∈ conjugatePowersSubgroup l e f := l.cs.1 m ▸ generator_pow_mem_powersSubgroup l.x _ m.succ.succ
theorem map_eq_one_and_le_one_or_ofAdd_one_and_eq_pow (h : ∀ m, f m ≤ 1) (i) : l.s (l.x i) = 1 ∧ (Fin.cons 0 (Fin.cons (p ^ k) f) : Fin _ → ℕ) i ≤ 1 ∨ l.s (l.x i) = ofAdd 1 ∧ (Fin.cons 0 (Fin.cons (p ^ k) f) : Fin _ → ℕ) i = p ^ k := by
  refine Fin.cases (.inl ⟨l.cl.2.2.2.2.1, zero_le_one⟩) (Fin.cases (.inr ⟨l.cl.2.2.2.2.2.1, rfl⟩) fun m => .inl ⟨?_, h m⟩) i
  obtain ⟨d, e1, -, e2⟩ := l.cl.2.2.2.2.2.2 (l.G m.succ).1 (l.G m.succ).2
  rwa [Subtype.ext (e1.trans (l.cs.1 m).symm)] at e2
variable (ft : IsMarkedLevelLayer T V l t t' a R)
include ft
theorem mem_layerSubgroup_iff_mem_level_zero {u : Y.Q} : u ∈ l.U ↔ u ∈ TowerLevelSubgroup t t' a 0 := by rw [← ft.1]; rfl
theorem lv_eq_lk (k : ℕ) : TowerLevelSubgroup t t' a k = CurveTowers.T.B.CharacterLevelSubgroup₂ l.s k := by
  ext d
  refine ⟨fun h => ⟨⟨d, (mem_layerSubgroup_iff_mem_level_zero ft).2 (level_antitone₂ a k.zero_le h)⟩, Ideal.mem_span_singleton.2 ?_, rfl⟩, ?_⟩
  · rw [← (ft.2.1 _).2]; exact (mem_lv_iff_pow_dvd.1 h).2
  · rintro ⟨d, h, rfl⟩
    exact mem_lv_iff_pow_dvd.2 ⟨⟨_, (ft.2.1 d).1⟩, by rw [Subgroup.subtype_apply, (ft.2.1 d).2]; exact Ideal.mem_span_singleton.1 h⟩
theorem character_eq_one_iff_layerCharacter_eq_one {d : l.U.toSubgroup} : t d = 1 ↔ l.τ d = 1 := by
  rw [← toAdd_eq_zero, (ft.2.1 d).1, mul_eq_zero, toAdd_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))]
theorem characters_apply_generator_one : t (l.x 1) = 1 ∧ t' (l.x 1) = ofAdd 1 := ⟨(character_eq_one_iff_layerCharacter_eq_one ft).2 l.cl.2.2.2.1, (ft.2.1 _).2.trans l.cl.2.2.2.2.2.1⟩
theorem conj_generator_mem_ker_inf_ker (i q) : cu S i q ∈ t.ker ⊓ t'.ker := by
  obtain ⟨d, e1, e2, e3⟩ := l.cl.2.2.2.2.2.2 i q
  exact e1 ▸ ⟨(character_eq_one_iff_layerCharacter_eq_one ft).2 e2, (ft.2.1 _).2.trans e3⟩
theorem conjugatePowersSubgroup_le_lv_and_ker (ab : IsUnramifiedClassBasis T t t') : conjugatePowersSubgroup l (p ^ k) f ≤ TowerLevelSubgroup t t' a k ∧ conjugatePowersSubgroup l (p ^ k) f ≤ t.ker :=
  ⟨conjugatePowersSubgroup_le_of_conj_mem (lvO ab a k).isClosed (fun u _ => (lv_normal a k).conj_mem _ ((pow_mem_lv_iff_pow_dvd (characters_apply_generator_one ft).1 (characters_apply_generator_one ft).2 _).2 dvd_rfl) u) fun _ u _ => (lv_normal a k).conj_mem _ (pow_mem (ker_inf_ker_le_level a k (conj_generator_mem_ker_inf_ker ft _ _)) _) u,
    conjugatePowersSubgroup_le_of_conj_mem (isClosed_singleton.preimage ab.2.1) (fun u _ => t.normal_ker.conj_mem _ (pow_mem (characters_apply_generator_one ft).1 _) u) fun _ u _ => t.normal_ker.conj_mem _ (pow_mem (conj_generator_mem_ker_inf_ker ft _ _).1 _) u⟩
theorem indexedValuationSubring_zero : indexedValuationSubring T V l 0 = V 0 := by rw [indexedValuationSubring, ft.2.2.1]; exact w2_m1
theorem conjugatePowersSubgroup_le_towerAuxiliarySubgroup (cv : M.EllipticCuspCondition T S V) (h : M.HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R' y) (hσ : T.af ((l.x 1).1 ^ p ^ k) y = y)
    (hf : ∀ m, p ∣ f m ∨ ∀ W ∈ R', ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W (indexedValuationSubring T V l m.succ)) : conjugatePowersSubgroup l (p ^ k) f ≤ towerAuxiliarySubgroup y := by
  refine conjugatePowersSubgroup_le_of_conj_mem isClosed_towerAuxiliarySubgroup (fun u hu => ?_) fun m u hu => ?_
  · have hv : (u * ((l.x 1).1 ^ (t' u).toAdd.appr k)⁻¹)⁻¹ ∈ TowerLevelSubgroup t t' a k := inv_mem (mem_lv_iff_pow_dvd.2 ⟨by simpa [(characters_apply_generator_one ft).1] using (mem_lv_iff_pow_dvd.1 ((mem_layerSubgroup_iff_mem_level_zero ft).1 hu)).1, by
      simpa [(characters_apply_generator_one ft).2, sub_eq_add_neg] using Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (t' u).toAdd)⟩)
    obtain ⟨c, -, hc⟩ := exists_rootOfUnity_smul_of_pow_mem_fixed h.1 h.2.1 hv
    generalize (t' u).toAdd.appr k = j at hc
    show T.af _ y = y
    rw [show u * (l.x 1).1 ^ p ^ k * u⁻¹ = u * ((l.x 1).1 ^ j)⁻¹ * ((l.x 1).1 ^ p ^ k * (u * ((l.x 1).1 ^ j)⁻¹)⁻¹) by group, tower_action_mul₂, tower_action_mul₂ ((l.x 1).1 ^ p ^ k), hc, tower_action_smul₂, hσ, ← hc, ← tower_action_mul₂,
      mul_inv_cancel, tower_action_one]
  rw [← conj_pow]
  rcases hf m with ⟨j, e⟩ | o
  · obtain ⟨c, c1, hc⟩ := exists_rootOfUnity_smul_of_pow_mem_fixed h.1 h.2.1 ((lv_normal a k).conj_mem _ (ker_inf_ker_le_level a k (conj_generator_mem_ker_inf_ker ft (l.G m.succ).1 (l.G m.succ).2)) u)
    have : ∀ n, T.af ((u * cu S (l.G m.succ).1 (l.G m.succ).2 * u⁻¹) ^ n) y = c ^ n • y := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, tower_action_one, one_smul]
      | succ n ih => rw [pow_succ, tower_action_mul₂, hc, tower_action_smul₂, ih, smul_smul, pow_succ']
    show T.af _ y = y
    rw [this, e, pow_mul, c1, one_pow, one_smul]
  · refine pow_mem (((h.2.2 _ (translate_isPlace (translate_isPlace (cv.1 (l.G m.succ).1).1 (l.G m.succ).2) u)).resolve_right fun ⟨W, hW, c⟩ => o W hW (conjugatePlaces_trans c (conjugatePlaces_symm ⟨u, (mem_layerSubgroup_iff_mem_level_zero ft).1 hu, rfl⟩))) _ ?_) _
    rw [cu, ← translate_mul_eq_translate_translate, ← translate_mul_eq_translate_translate, inv_mul_cancel_right, ← mul_assoc, inv_mul_cancel_right, translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, ((cv.1 _).2 _).2 ⟨_, rfl⟩]
theorem lg_lv_zero_of_cu_of_mem_fx (cv : M.EllipticCuspCondition T S V) (y0 : y ≠ 0) (h : y ∈ fx (Qb p) T.af l.N) {W} (h' : y ^ p ∈ fx (Qb p) T.af W) : M.HasRootsUnramifiedOffOrbits T W (TowerLevelSubgroup t t' a 0) R y := by
  refine ⟨y0, h', fun W pl => or_iff_not_imp_right.2 fun o d hd => by_contra fun n => ?_⟩
  obtain ⟨i, q, rfl⟩ := cv.2 W d pl (fun e => n (by rw [e, tower_action_one])) hd
  obtain ⟨m, ⟨e1, e2⟩, -⟩ := l.cs.2.1 (i, q)
  dsimp only at e1 e2
  subst e1
  have c : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) (indexedValuationSubring T V l m) (mv T q (V (l.G m).1)) := ⟨_, (mem_layerSubgroup_iff_mem_level_zero ft).1 e2, by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right]⟩
  obtain ⟨τ, hτ⟩ := ((cv.1 (l.G m).1).2 (q⁻¹ * d * q)).1 (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, hd, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1])
  cases m using Fin.cases with
  | zero => exact o ⟨_, ft.2.2.2 ▸ .inl (indexedValuationSubring_zero ft), c⟩
  | succ m =>
    by_cases hm : m ∈ l.𝓜
    · exact o ⟨_, ft.2.2.2 ▸ .inr ⟨m, hm, rfl⟩, c⟩
    have g : cu S (l.G m.succ).1 (l.G m.succ).2 ∈ l.N := by
      have := conj_pow_mem_conjugatePowersSubgroup (e := p ^ l.k) (f := fun m => if m ∈ l.𝓜 then p ^ l.a else 1) m
      simp only [if_neg hm, pow_one] at this
      exact this
    have : ∀ z : ℤ_[p], (l.G m.succ).2 * S.c (l.G m.succ).1 (ofAdd z) * (l.G m.succ).2⁻¹ ∈ l.N := fun z => by
      refine PadicInt.denseRange_natCast.induction_on z ((lt_cl _ _).preimage (f := fun z => (l.G m.succ).2 * S.c (l.G m.succ).1 (ofAdd z) * (l.G m.succ).2⁻¹) (by fun_prop)) fun j => ?_
      rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]
      exact pow_mem g j
    refine n (tower_mem_fixedField_iff₂.1 h d ?_)
    have := conj_mem_normal_closure_powers _ _ e2 (this τ.toAdd)
    rw [ofAdd_toAdd, hτ] at this
    convert this using 1
    · rfl
    group
theorem not_cw_lv_zero_indexedValuationSubring (ab : ∀ i q j o, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) (mv T o (V j)) (mv T q (V i)) ↔ CuspRelationOverLayer (TowerLevelSubgroup t t' a 0) (i, q) (j, o)) (m : Fin l.ν) :
    (∀ W ∈ ({V 0} : Set _), ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W (indexedValuationSubring T V l m.succ)) ∧ (m ∉ l.𝓜 → ∀ W ∈ R, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W (indexedValuationSubring T V l m.succ)) := by
  have u : ∀ m', PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) (indexedValuationSubring T V l m') (indexedValuationSubring T V l m.succ) → m' = m.succ := fun m' c =>
    (l.cs.2.1 (l.G m.succ)).unique (ft.1 ▸ (ab _ _ _ _).1 c) ⟨rfl, by simp⟩
  have z : ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) (V 0) (indexedValuationSubring T V l m.succ) := fun c => (Fin.succ_ne_zero m).symm (u 0 ((indexedValuationSubring_zero ft).symm ▸ c))
  refine ⟨by rintro _ rfl; exact z, fun hm W hW => ?_⟩
  rw [ft.2.2.2] at hW
  rcases hW with rfl | ⟨m', h, rfl⟩
  · exact z
  · exact fun c => hm (Fin.succ_injective _ (u _ c) ▸ h)
variable (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hζ
theorem exists_character_on_conjugatePowersSubgroup (ab : IsUnramifiedClassBasis T t t') : ∃ (e : TowerLevelSubgroup t t' a k →* Multiplicative ℤ_[p]) (y : T.KK), ClassKillsSubgroup (conjugatePowersSubgroup l (p ^ k) f) e ∧ Km T ζ e 1 y ∧ Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) y := by
  obtain ⟨y, hy⟩ := exists_km_of_continuous_openSubgroup (T := T) hζ ⊤ (t.comp (⊤ : Subgroup _).subtype) (ab.2.1.comp continuous_subtype_val) (a + 1)
  have le : TowerLevelSubgroup t t' a k ≤ l.U.toSubgroup := ft.1 ▸ level_antitone₂ a k.zero_le
  refine ⟨l.τ.comp (Subgroup.inclusion le), y, ⟨(conjugatePowersSubgroup_le_lv_and_ker ft ab).1, l.cl.1.comp (continuous_subtype_val.subtype_mk _), fun d hd => (character_eq_one_iff_layerCharacter_eq_one ft).1 ((conjugatePowersSubgroup_le_lv_and_ker ft ab).2 hd)⟩, ⟨hy.1, fun d => ?_⟩, hy⟩
  have c : ∀ j, ζ (j + 1) ^ p ^ j = ζ 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', pow_mul, (hζ _).2, i]
  rw [hy.2 ⟨d, trivial⟩, ← c a, ← pow_mul]
  congr 1
  refine pow_appr_eq_pow_of_toZModPow_eq (hζ _).1.pow_eq_one ?_
  rw [← map_natCast (PadicInt.toZModPow (a + 1)), ← sub_eq_zero, ← map_sub, ← pow_dvd_iff_toZModPow_eq_zero]
  convert mul_dvd_mul_left ((p : ℤ_[p]) ^ a) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (l.τ ⟨d, le d.2⟩).toAdd)) using 1
  · rw [pow_add]
  · rw [mul_sub, ← (ft.2.1 _).1, Nat.cast_mul, Nat.cast_pow]
    rfl
theorem layer_le_towerAuxiliarySubgroup {e : TowerLevelSubgroup t t' a l.k →* Multiplicative ℤ_[p]} (kl : ClassKillsSubgroup (conjugatePowersSubgroup l (p ^ l.k) fun m => if m ∈ l.𝓜 then 0 else 1) e) (h : Km T ζ e l.a y) : l.N ≤ towerAuxiliarySubgroup y := by
  have o : ∀ d ∈ conjugatePowersSubgroup l (p ^ l.k) fun m => if m ∈ l.𝓜 then 0 else 1, d ∈ towerAuxiliarySubgroup y := fun d hd => (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ h).2 ⟨d, kl.1 hd⟩ (by rw [kl.2.2 _ hd]; simp)
  refine conjugatePowersSubgroup_le_of_conj_mem isClosed_towerAuxiliarySubgroup (fun u hu => o _ (conj_mem_normal_closure_powers _ _ hu generator_pow_mem_conjugatePowersSubgroup)) fun m u hu => ?_
  by_cases hm : m ∈ l.𝓜
  · rw [if_pos hm, ← conj_pow]
    exact (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ h).2 (⟨_, (lv_normal a l.k).conj_mem _ (ker_inf_ker_le_level a l.k (conj_generator_mem_ker_inf_ker ft (l.G m.succ).1 (l.G m.succ).2)) u⟩ ^ p ^ l.a) (by rw [map_pow]; simp)
  · exact o _ (conj_mem_normal_closure_powers _ _ hu (by simpa only [if_neg hm] using conj_pow_mem_conjugatePowersSubgroup (e := p ^ l.k) (f := fun m => if m ∈ l.𝓜 then 0 else 1) m))
end ProPGrothendieck.CurveTowers.U
