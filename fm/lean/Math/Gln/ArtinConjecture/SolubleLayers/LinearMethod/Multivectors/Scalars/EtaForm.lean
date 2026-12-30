import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Projection
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.GenericPrincipalSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.CentralAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeltaOperator
noncomputable section
namespace ArtinSoluble.L.Multivectors.NewVectorScalars
open Filter Topology C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} {N c c' : ℕ} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {𝒱 : Weight N}
  {δ : Kˣ →ₜ* ℂ_[p]ˣ} {α : EndValuedBanachSpace F 𝒱} {Λ : Line K N} {R : Type} [CommRing R] [Algebra ℂ_[p] R] {s t : Bool} {η : Fin N → Kˣ →* Rˣ}
  {ω : GL (Fin N) K → R} {ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R} {y : Bool → ℕ → GL (Fin N) K →₀ R} {Φ : GL (Fin N) K → ℂ_[p]}

omit [FiniteDimensional ℚ_[p] K] in
variable (Λ R) in
theorem inv_onSide (s) (x : GL (Fin N) K) : ∀ᶠ c in atTop, ∀ f : GL (Fin N) K → R,
    (∀ (k : Λ.J) g, f (onSide s k.1 g) = (Λ.ϰ k : ℂ_[p]) • f g) → Inv s c (f ∘ onSide s x) := by
  obtain ⟨c, h⟩ := (small Λ).exists
  filter_upwards [PS.eventually_conj x c, PS.eventually_conj x⁻¹ c] with n a b f hf u hu
  obtain ⟨v, hv, e⟩ : ∃ v ∈ cong K N c, ∀ g, onSide s x (onSide s u g) = onSide s v (onSide s x g) := by
    cases s
    exacts [⟨_, a u hu, by simp [mul_assoc]⟩, ⟨_, b u hu, by simp [mul_assoc]⟩]
  obtain ⟨k, one, rfl⟩ := h v hv
  ext g
  simp only [Function.comp, e, hf, one, Units.val_one, one_smul]

theorem sph_mul (sph : Λ.IsSph η ω) (g h) : Λ.mean (fun k => ω (g * k * h)) = ω g * ω h := by
  obtain ⟨f, hf, ⟨x, one⟩, -, e⟩ := sph.line
  have inv (z) : ∀ᶠ c in atTop, ∀ x, Inv true c fun k => f (x * k * z) := (inv_onSide Λ R true z).mono fun c h x => by
    simpa [Function.comp_def, mul_assoc] using h (fun g => f (x * g)) fun k g => by simp [← mul_assoc, hf.right]
  obtain ⟨c, a, b⟩ := ((inv h).and (inv_onSide Λ R true h)).exists
  replace b : Inv true c fun k => ω (g * k * h) := by
    simpa [Function.comp_def, mul_assoc] using b (fun z => ω (g * z)) fun k z => by simpa [mul_assoc] using sph.isSph_equivariant_onSide true k (g * z)
  obtain ⟨T, _, w, k, -, m⟩ := exists_mean Λ c
  obtain ⟨c', a', b'⟩ := ((inv g).and (eventually_all.2 fun i => inv (g * k i * h))).exists
  obtain ⟨T', _, w', k', -, m'⟩ := exists_mean Λ c'
  have val {z} (i : Inv true c' fun k => f (x * k * z)) : ω z = ∑ j, w' j • f (x * k' j * z) := by rw [← m' i, e, one, mul_one]
  rw [m b, val (a' x)]
  simp only [val (b' _ x), Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_mul_assoc, mul_comm _ (ω h), ← e, m (a _), Finset.smul_sum]
  simp only [mul_assoc, smul_comm (w' j)]

theorem form_move (sph : Λ.IsSph η ω) (hℓ : Λ.IsForm δ ω ℓ) (h : α ∈ testVectors F 𝒱 δ)
    (equi : ∀ k : Λ.J, move δ s k α = (Λ.ϰ k : ℂ_[p]) • α) (g) : ℓ (Λ.proj δ (move δ s g α)) = ω g * ℓ (Λ.proj δ α) := by
  obtain ⟨c, inv⟩ := (inv_onSide Λ R (!s) g).exists
  obtain ⟨T, _, w, k, one, m⟩ := exists_mean Λ c
  obtain ⟨P, hP⟩ := exists_linearMap_eq_proj F 𝒱 δ Λ
  obtain ⟨x, e⟩ : ∃ x : GL (Fin N) K →₀ R, ∀ f : GL (Fin N) K → R, comb x f = ∑ i, w i • f (onSide s (k i).1 g) - ω g * f 1 :=
    ⟨∑ i, .single (onSide s (k i).1 g) (algebraMap _ _ (w i)) - .single 1 (ω g), fun f => by
      rw [comb, ← Finsupp.linearCombination_apply, map_sub, map_sum]; simp [Algebra.smul_def]⟩
  have := hℓ _ α h.choose_spec s x fun z => by
    have i := inv (ω ∘ onSide s z) fun k x => .trans (by cases s <;> simp [mul_assoc]) (sph.isSph_equivariant_onSide (!s) k _)
    rw [e, sub_eq_zero]
    refine .trans (.trans (by cases s <;> rfl) (m i).symm) ?_
    cases s
    · simpa [Function.comp_def, mul_assoc, mul_comm (ω z)] using sph_mul sph z g
    · simpa [Function.comp_def] using sph_mul sph g z
  simpa only [e, sub_eq_zero, move_onSide, equi, move_smul, move_one, hP _ (move_mem h s g), hP _ (Submodule.smul_mem _ _ (move_mem h s g)),
    map_smul, smul_smul, ← Finset.sum_smul, one, one_smul] using this

variable (Λ δ ℓ) in
def both (s : Bool) (x x' : GL (Fin N) K →₀ R) (α : EndValuedBanachSpace F 𝒱) : R :=
  comb x fun g => comb x' fun h => ℓ (Λ.proj δ (move δ s g (move δ (!s) h α)))

theorem both_eq (x x') : both δ Λ ℓ s x x' α =
    ∑ g ∈ x.support, ∑ h ∈ x'.support, x g * x' h * ℓ (Λ.proj δ (move δ s g (move δ (!s) h α))) := by
  simp only [both, comb, Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem both_comm (x x') : both δ Λ ℓ s x x' α = both δ Λ ℓ (!s) x' x α := by
  rw [both_eq, both_eq, Finset.sum_comm]; simp only [Bool.not_not, move_comm s.not_ne_self, mul_comm (x _)]

theorem both_move (E : IsEdge η ω y) (hℓ : Λ.IsForm δ ω ℓ) {b d} (hb : Upper b d) (l : Level δ c α) (l' : Level δ c' (move δ s b α)) (x) :
    both δ Λ ℓ s (y s c') x (move δ s b α) = borel η s d * both δ Λ ℓ s (y s c) x α := by
  let φ (β : EndValuedBanachSpace F 𝒱) : R := comb x fun h => ℓ (Λ.proj δ (move δ (!s) h β))
  have e (z β) : both δ Λ ℓ s z x β = comb z fun g => φ (move δ s g β) := by simp only [both, φ, move_comm s.not_ne_self]
  have := E.borel R (fun g => φ (move δ s g α)) s c c' b d (fun z rel => by
    obtain k := fun h => hℓ _ _ (move_mem ⟨c, l⟩ (!s) h).choose_spec s z rel
    rw [← e, both_comm]
    simp only [both, Bool.not_not, move_comm s.not_ne_self, k]
    simp [comb]) hb (l.inv s φ)
  simp only [Function.comp_def, move_onSide] at this
  rw [e, e]; exact this (l'.inv s φ)

theorem both_level (E : IsEdge η ω y) (hℓ : Λ.IsForm δ ω ℓ) (l : Level δ c α) (l' : Level δ c' α) (x) :
    both δ Λ ℓ s (y s c') x α = both δ Λ ℓ s (y s c) x α := by
  simpa [move_one, borel, modul] using both_move (s := s) (c' := c') E hℓ (b := 1) (d := 1) ⟨Matrix.blockTriangular_one, by simp⟩ l (by rwa [move_one]) x

variable (Λ δ ℓ y) in
def IsEtaForm (Z : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R) : Prop :=
  ∀ {c c' α}, Level δ c α → Level δ c' α → ∀ s, Z α = both δ Λ ℓ s (y s c) (y (!s) c') α

theorem exists_isEtaForm (E : IsEdge η ω y) (hℓ : Λ.IsForm δ ω ℓ) : ∃ Z, IsEtaForm δ Λ ℓ y Z := by
  obtain ⟨P, hP⟩ := exists_linearMap_eq_proj F 𝒱 δ Λ
  obtain ⟨Z, h⟩ := exists_limit fun n => ∑ g ∈ (y true n).support, ∑ h ∈ (y false n).support,
    (y true n g * y false n h) • ℓ ∘ₗ P ∘ₗ (moveContinuousLinearMap F 𝒱 δ true g).toLinearMap ∘ₗ (moveContinuousLinearMap F 𝒱 δ false h).toLinearMap
  have {c c'} {α : EndValuedBanachSpace F 𝒱} (l : Level δ c α) (l' : Level δ c' α) : Z α = both δ Λ ℓ true (y true c) (y (!true) c') α := h _ _ <| by
    filter_upwards [eventually_ge_atTop c] with n le
    rw [both_level E hℓ (l.mono le) l, both_comm, both_level E hℓ (l.mono le) l', ← both_comm, both_eq]
    simp only [LinearMap.sum_apply, hP _ (move_mem (move_mem ⟨c, l⟩ _ _) _ _)]; rfl
  refine ⟨Z, fun l l' s => ?_⟩
  cases s
  exacts [(this l' l).trans (both_comm ..), this l l']

variable {Z : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R}

theorem IsEtaForm.isEta (h : IsEtaForm δ Λ ℓ y Z) (E : IsEdge η ω y) (hℓ : Λ.IsForm δ ω ℓ) : BerkovichSpaces.IsEta η (tr δ) {α | ∃ c, Level δ c α} Z := by
  have key {α} (m : α ∈ testVectors F 𝒱 δ) (s) {b d} (hb : Upper b d) : Z (move δ s b α) = borel η s d * Z α := by
    obtain ⟨c, l⟩ := m
    obtain ⟨n, k, le⟩ := ((level_move F 𝒱 c s b).and (eventually_ge_atTop c)).exists
    rw [h (k _ _ l) (k _ _ l) s, both_move E hℓ hb l (k _ _ l), h l (l.mono le) s]
  intro α m b d b' d' u u'
  have e : tr δ b b' α = move δ false b'⁻¹ (move δ true b⁻¹ α) := by simp [move, tr_tr]
  rw [e, smul_eq_mul, mul_assoc, ← key (move_mem (move_mem m _ _) _ _) _ u', ← move_onSide, onSide, inv_mul_cancel, move_one,
    ← key (move_mem m _ _) _ u, ← move_onSide, onSide, mul_inv_cancel, move_one]

theorem both_has (sph : Λ.IsSph η ω) (hℓ : Λ.IsForm δ ω ℓ) (H : Λ.Has δ α) (x x' g h) :
    both δ Λ ℓ true x x' (move δ true g (move δ false h α)) = comb x (ω ∘ onSide true g) * comb x' (ω ∘ onSide false h) * ℓ α := by
  have m : α ∈ testVectors F 𝒱 δ := FarAux.level H
  have this (g h) : ℓ (Λ.proj δ (move δ true g (move δ false h α))) = ω g * (ω h * ℓ α) := by
    rw [form_move sph hℓ (move_mem m _ _) fun k => by rw [move_comm (by decide), H, move_smul], form_move sph hℓ m (H _), FarAux.proj_eq H]
  simp only [both_eq, Bool.not_true, move_comm Bool.false_ne_true, ← move_onSide, this, comb, Finsupp.sum]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Function.comp, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℚ_[p] K] in
theorem isCc_onSide (h : IsCc Φ) (s) (g : GL (Fin N) K) : IsCc (Φ ∘ onSide s g) := by
  have (e : GL (Fin N) K ≃ₜ GL (Fin N) K) : IsCc (Φ ∘ e) := ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
  cases s
  exacts [this (.mulLeft g), this (.mulRight g)]

omit [FiniteDimensional ℚ_[p] K] in
theorem isCc_inv (h : IsCc Φ) (s) : ∀ᶠ c in atTop, Inv s c Φ := by
  have : ∀ᶠ u in 𝓝 1, ∀ g ∈ tsupport Φ, Φ (onSide s u g) = Φ g := h.2.isCompact.eventually_forall_of_forall_eventually fun g _ => by
    have : Continuous fun z : GL (Fin N) K × GL (Fin N) K => onSide s z.1 z.2 := by cases s <;> simp only [onSide] <;> fun_prop
    filter_upwards [(h.1.comp_continuous this).eventually_eq (1, g),
      (h.1.comp_continuous continuous_snd).eventually_eq ((1 : GL (Fin N) K), g)] with z a b
    exact a.trans (.trans (by cases s <;> simp) b.symm)
  refine (hasBasis_cong.eventually_subset this).mono fun c k u hu => funext fun g => by_contra fun n => n ?_
  refine (image_eq_zero_of_notMem_tsupport (f := Φ) fun m => n ?_).trans (image_eq_zero_of_notMem_tsupport (mt (k hu g) n)).symm
  exact (k ((PS.CongruenceSubgroupOfDepth K N c).inv_mem hu) _ m).symm.trans (by cases s <;> simp)

theorem move_testMultivector (pos : F.PosOn t 𝒱 δ) (h : IsCc Φ) (s g) : move δ s g (F.tM t 𝒱 δ Φ) = F.tM t 𝒱 δ (Φ ∘ onSide (!s) g⁻¹) := by
  have this (g k) : tr δ g k (F.tM t 𝒱 δ Φ) = F.tM t 𝒱 δ fun x => Φ (g * x * k) := by
    ext u v a
    refine .trans ?_ (congrFun₂ (pos.act_t h g k a) u v)
    simp only [tr, ZeroAtInftyContinuousMap.smul_apply, Symb.sum_apply, Matrix.mul_apply, Model.act_t_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  cases s <;> simp [move, this, Function.comp_def]

variable (F 𝒱) in
theorem eventually_level_tM (h : IsCc Φ) : ∀ᶠ c in atTop, ∀ {t δ}, F.PosOn t 𝒱 δ → Level δ c (F.tM t 𝒱 δ Φ) :=
  (eventually_all.2 (isCc_inv h)).mono fun c k _ _ pos s u hu => by rw [move_testMultivector pos h, k _ _ ((PS.CongruenceSubgroupOfDepth K N c).inv_mem hu)]

variable (K N) in
def ind (c : ℕ) : GL (Fin N) K → ℂ_[p] := nebentypusIndicator (PS.CongruenceSubgroupOfDepth K N c) 1

omit [FiniteDimensional ℚ_[p] K] in
open Classical in
theorem ind_apply (g) : ind K N c g = if g ∈ PS.CongruenceSubgroupOfDepth K N c then 1 else 0 := by simp [ind, nebentypusIndicator, Function.extend]

theorem isCc_ind : IsCc (ind K N c) :=
  isCc_nebentypusIndicator₂ PS.isOpen_congruenceSubgroupOfDepth (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (PS.CongruenceSubgroupOfDepth K N c)))) (.const 1)

variable (F 𝒱) in
theorem tM_eq_sum_cosets (h : IsCc Φ) (inv : Inv true c Φ) : ∃ (T : Type) (_ : Fintype T) (g : T → GL (Fin N) K), (∀ i, Φ (g i) ≠ 0) ∧
    (Φ 1 ≠ 0 → Nonempty T) ∧ ∀ {t δ}, F.PosOn t 𝒱 δ → F.tM t 𝒱 δ Φ = ∑ i, Φ (g i) • move δ true (g i) (F.tM t 𝒱 δ (ind K N c)) := by
  have := QuotientGroup.discreteTopology (PS.isOpen_congruenceSubgroupOfDepth (K := K) (N := N) (c := c))
  have out := apply_out (f := Φ) (U := PS.CongruenceSubgroupOfDepth K N c) fun u hu => congrFun (inv u hu)
  have fin : {q : _ ⧸ PS.CongruenceSubgroupOfDepth K N c | Φ q.out ≠ 0}.Finite :=
    (h.2.isCompact.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q m => ⟨_, subset_tsupport Φ m, q.out_eq⟩
  have := fin.fintype
  refine ⟨_, this, (·.1.out), (·.2), fun n => ⟨⟨_, (out 1).trans_ne n⟩⟩, fun {t δ} pos => ?_⟩
  have cc (g) := isCc_onSide (isCc_ind (K := K) (N := N) (c := c)) false g
  have e : Φ = ∑ q : {q : _ ⧸ PS.CongruenceSubgroupOfDepth K N c | Φ q.out ≠ 0}, Φ q.1.out • ind K N c ∘ onSide false q.1.out⁻¹ := by
    classical
    ext x
    rw [Finset.sum_set_coe (f := fun q : _ ⧸ PS.CongruenceSubgroupOfDepth K N c => Φ q.out • ind K N c ∘ onSide false q.out⁻¹)]
    simp [ind_apply, ← QuotientGroup.eq, out]
  funext u v
  conv_lhs => rw [e]
  have c' (a : ℂ_[p]) {Ψ : GL (Fin N) K → ℂ_[p]} (h : IsCc Ψ) : IsCc (a • Ψ) := ⟨h.1.comp (a * ·), h.2.comp_left (g := (a * ·)) (mul_zero _)⟩
  rw [pos.tM_finset_sum _ fun q _ => c' _ (cc _)]
  simp only [Finset.sum_apply, move_testMultivector pos isCc_ind, Pi.smul_apply, Bool.not_true]
  refine Finset.sum_congr rfl fun q _ => ZeroAtInftyContinuousMap.ext fun a => ?_
  simpa only [Model.t, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply, ZeroAtInftyContinuousMap.smul_apply] using
    congrFun₃ (pos.t_smul (cc q.1.out⁻¹) (Φ q.1.out)) a u v

variable (F 𝒱) in
theorem exists_form_proj_tM_eq_mul (sph : Λ.IsSph η ω) (h : IsCc Φ) : ∃ a : R, ∀ {t δ} {ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R}, F.PosOn t 𝒱 δ → Λ.IsForm δ ω ℓ →
    ℓ (Λ.proj δ (F.tM t 𝒱 δ Φ)) = a * ℓ (Λ.t F 𝒱 t δ) := by
  obtain ⟨c, i, i₀⟩ := ((isCc_inv h true).and (isCc_inv (FarAux.isCc_nebentypusIndicator Λ) true)).exists
  obtain ⟨T, _, g, -, -, e⟩ := tM_eq_sum_cosets F 𝒱 h i
  obtain ⟨S, _, k, hk, ne, e₀⟩ := tM_eq_sum_cosets F 𝒱 (FarAux.isCc_nebentypusIndicator Λ) i₀
  have := ne ((FarAux.nebentypusIndicator_of_mem Λ 1).trans_ne (by simp))
  lift k to S → Λ.J using fun i => not_imp_comm.1 (FarAux.nebentypusIndicator_of_notMem Λ _) (hk i)
  refine ⟨∑ i, Φ (g i) • (Fintype.card S : ℂ_[p])⁻¹ • ω (g i), fun {t δ ℓ} pos hℓ => ?_⟩
  obtain ⟨P, hP⟩ := exists_linearMap_eq_proj F 𝒱 δ Λ
  have mem {Φ} (h : IsCc Φ) : F.tM t 𝒱 δ Φ ∈ testVectors F 𝒱 δ := (eventually_level_tM F 𝒱 h).exists.imp fun _ l => l pos
  have m := mem (isCc_ind (c := c))
  have sw (k : Λ.J) : move δ true k (F.tM t 𝒱 δ (ind K N c)) = move δ false k (F.tM t 𝒱 δ (ind K N c)) := by
    rw [move_testMultivector pos isCc_ind, move_testMultivector pos isCc_ind]
    refine congrArg _ (funext fun x => ?_)
    have : k.1⁻¹ * x ∈ PS.CongruenceSubgroupOfDepth K N c ↔ x * k.1⁻¹ ∈ PS.CongruenceSubgroupOfDepth K N c := ⟨fun h => by simpa using PS.conj_mem (PS.le_K0 Λ.int k.2) h,
      fun h => by simpa [mul_assoc] using PS.conj_mem (PS.le_K0 Λ.int k⁻¹.2) h⟩
    simp only [Function.comp, Bool.not_true, Bool.not_false, onSide, ind_apply]
    congr 1; exact propext this
  have key (g) : ℓ (P (move δ true g (F.tM t 𝒱 δ (ind K N c)))) = (Fintype.card S : ℂ_[p])⁻¹ • (ω g * ℓ (Λ.t F 𝒱 t δ)) := by
    have H := FarAux.has_t Λ pos
    rw [eq_inv_smul_iff₀ (by simp), ← FarAux.proj_eq H, ← form_move sph hℓ (FarAux.level H) (H true), hP _ (move_mem (FarAux.level H) _ _),
      Line.t, e₀ pos]
    simp only [move_sum, move_smul, map_sum, map_smul, sw, move_comm Bool.false_ne_true.symm, FarAux.nebentypusIndicator_of_mem,
      ← hP _ (move_mem (move_mem m _ _) _ _), proj_move Λ (move_mem m _ _), hP _ (move_mem m _ _), inv_smul_smul₀ (Units.ne_zero _),
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [hP _ (mem h), e pos]
  simp only [map_sum, map_smul, key, Finset.sum_mul, smul_mul_assoc]

variable (F 𝒱 Λ ω y) in
def Ratio (Φ : GL (Fin N) K → ℂ_[p]) (a : R) : Prop := ∀ {t δ} {ℓ Z : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R}, F.PosOn t 𝒱 δ → Λ.IsForm δ ω ℓ →
  IsEtaForm δ Λ ℓ y Z → Z (F.tM t 𝒱 δ Φ) = a * ℓ (Λ.t F 𝒱 t δ)

variable (F 𝒱 y) in
theorem exists_ratio (sph : Λ.IsSph η ω) (h : IsCc Φ) : ∃ a, Ratio F 𝒱 Λ ω y Φ a := by
  obtain ⟨c, l⟩ := (eventually_level_tM F 𝒱 h).exists
  choose a ha using fun g k : GL (Fin N) K => exists_form_proj_tM_eq_mul F 𝒱 sph (isCc_onSide (isCc_onSide h (!!true) k⁻¹) (!true) g⁻¹)
  refine ⟨∑ g ∈ (y true c).support, ∑ k ∈ (y (!true) c).support, y true c g * y (!true) c k * a g k, fun pos hℓ hZ => ?_⟩
  simp only [hZ (l pos) (l pos) true, both_eq, move_testMultivector pos h, move_testMultivector pos (isCc_onSide h _ _), ha _ _ pos hℓ, Finset.sum_mul, mul_assoc]

variable (F 𝒱) in
theorem exists_unit_ratio (sph : Λ.IsSph η ω) (E : IsEdge η ω y) : ∃ (Φ : _) (a : Rˣ), IsCc Φ ∧ Ratio F 𝒱 Λ ω y Φ a := by
  choose g u using E.unit
  have c₀ := FarAux.isCc_nebentypusIndicator Λ
  have c₁ := isCc_onSide c₀ (!false) (g false)⁻¹
  have c₂ := isCc_onSide c₁ (!true) (g true)⁻¹
  choose c u l using fun s => ((u s).and_eventually (eventually_level_tM F 𝒱 c₂)).exists
  refine ⟨_, ((u true).mul (u false)).unit, c₂, fun pos hℓ hZ => ?_⟩
  rw [hZ (l true pos) (l false pos) true, ← move_testMultivector pos c₁, ← move_testMultivector pos c₀]
  exact both_has sph hℓ (FarAux.has_t Λ pos) ..

end ArtinSoluble.L.Multivectors.NewVectorScalars
