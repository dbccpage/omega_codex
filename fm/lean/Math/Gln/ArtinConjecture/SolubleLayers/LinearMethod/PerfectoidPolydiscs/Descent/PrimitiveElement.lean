import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.Vieta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.CompletedAlgebraicClosure
noncomputable section
open Filter Topology MvPolynomial
namespace ArtinSoluble.L.BerkovichSpaces.Desc
open AnalyticGerms₂ (val germs forms IsClosedGerm IsExactGerm Thick)
open Form (fn ofExt dX dFn d deg)
variable {p : ℕ} [Fact p.Prime] {I : Type} {n : ℕ} {k : ℤ}

theorem exists_limit {l : Filter (I → ℂ_[p])} (b : ∀ i, (· i) ∈ germs l) (U : Ultrafilter (I → ℂ_[p])) (le : ↑U ≤ l) :
    ∃ (Ω : Geo p) (w : I → Ω), ∀ P, Tendsto (‖eval · P‖) U.1 (𝓝 ‖aeval w P‖) := by
  have this (P) : ∃ r, Tendsto (‖eval · P‖) U.1 (𝓝 r) := by
    obtain ⟨_, m, ⟨B, b⟩, -⟩ := AnalyticGerms₂.mem_germs.1 (polyCylinder_mem b P)
    exact ((isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds' (U.map (‖eval · P‖)) (le (mem_of_superset m fun u m => by simpa using b u m))).imp fun _ => And.right
  choose r t using this
  let y : Pt p (MvPolynomial I ℂ_[p]) := ⟨r, fun a => ge_of_tendsto' (t a) fun _ => norm_nonneg _,
    fun a b => tendsto_nhds_unique (t _) (by simpa using (t a).mul (t b)),
    fun a b => le_of_tendsto_of_tendsto' (t _) ((t a).max (t b)) fun _ => by rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _,
    fun c => tendsto_nhds_unique (t _) (by simp)⟩
  exact ⟨y.Bar, y.bar ∘ X, fun P => by rw [← aeval_unique, ← Pt.of_apply, y.of_bar]; exact t P⟩

variable {H E L : Type} [NontriviallyNormedField H] [CompleteSpace H] [IsUltrametricDist H] [Algebra ℂ_[p] H]
  [NormedField E] [NormedAlgebra H E] [Algebra ℂ_[p] E] [IsScalarTower ℂ_[p] H E] [FiniteDimensional H E]
  [NormedField L] [NormedAlgebra ℂ_[p] L] [NormedAlgebra H L] [IsScalarTower ℂ_[p] H L] [IsUltrametricDist L]

variable (p) in
include p in
theorem norm_emb (τ : E →ₐ[H] L) (e) : ‖τ e‖ = ‖e‖ := pt_unique (H := H) (.of (τ.restrictScalars ℂ_[p])) (by simp) e

def Rep (v : Fin n ⊕ H → H) (s : I → MvPolynomial (Fin n ⊕ H) ℂ_[p]) (e : I → E) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ_[p] K] [Algebra H K] [IsScalarTower ℂ_[p] H K] (w : Fin n ⊕ H → K),
    (∀ a, aeval w (vietaMap ℂ_[p] H n a) = algebraMap H K (v a)) → ∃ τ : E →ₐ[H] K, ∀ i, aeval w (s i) = τ (e i)

theorem Rep.tendsto {v : Fin n ⊕ H → H} {s} {e : I → E} (h : Rep (p := p) v s e) (hv : ∀ a, v (.inr a) = a) :
    Tendsto (pm s) ((nr p v).comap (pm (vietaMap ℂ_[p] H n))) (nr p e) := by
  refine (tendsto_iff_ultrafilter ..).2 fun U le => ?_
  obtain ⟨Ω, w, t⟩ := exists_limit (roots_mem thick) U le
  let g := (aeval w).comp (aeval (R := ℂ_[p]) (vietaMap ℂ_[p] H n))
  have nm (P) : ‖g P‖ = ‖aeval v P‖ := tendsto_nhds_unique (t _)
    (((tendsto_nr v P).comp (tendsto_iff_comap.2 le)).congr fun _ => congrArg norm (eval_polyMap ..))
  obtain ⟨ι, hι⟩ : ∃ ι : H →ₐ[ℂ_[p]] Ω, ∀ P, ι (aeval v P) = g P := ⟨_, AlgHom.liftOfSurjective_apply (aeval v)
    (fun a => ⟨X (.inr a), by simp [hv]⟩) g fun P m => norm_eq_zero.1 ((nm P).trans (norm_eq_zero.2 m))⟩
  let _ := ArtinSoluble.P.Bdry.Closure.normedAlgebraOfIsometry ι.toRingHom fun a => by simpa [← hι, hv] using nm (X (.inr a))
  have : IsScalarTower ℂ_[p] H Ω := .of_algHom ι
  obtain ⟨τ, q⟩ := h Ω w fun a => show _ = ι _ by simpa [g] using (hι (X a)).symm
  exact (tendsto_polyMap (τ.restrictScalars ℂ_[p]) (norm_emb p τ) q).comp (AnalyticGerms₂.tendsto_nearTo (Φ := id) |>.2 t)

variable [CharZero H]
variable (p H E) in
theorem exists_model : ∃ (n : ℕ) (v : Fin n ⊕ H → H) (s : E → _), (∀ a, v (.inr a) = a) ∧ Rep (p := p) v s id ∧ (∀ a, s (algebraMap H E a) = X (.inr a)) ∧
    ∀ i : Fin n, ∃ c > 0, ∀ᶠ w in (nr p v).comap (pm (vietaMap ℂ_[p] H n)), c ≤ ‖eval w (diff p H i)‖ := by
  have B := Field.powerBasisOfFiniteOfSeparable H E
  obtain ⟨n, c, pos, m⟩ : ∃ (n : ℕ) (c : Fin n → H), 0 < n ∧ mon c = minpoly H B.gen :=
    ⟨_, _, minpoly.natDegree_pos B.isIntegral_gen, mon_coeff (minpoly.monic B.isIntegral_gen) rfl⟩
  have root (i) : Rep (p := p) (Sum.elim c id) (fun a : Option H => X (a.elim (.inl i) .inr)) (·.elim B.gen (algebraMap H E)) := fun K _ _ _ _ w h =>
    ⟨B.lift (w (.inl i)) (by simpa only [h, ← map_mon, Sum.elim_inl, m, Polynomial.eval_map_algebraMap] using eval_monic_aeval_vieta_eq_zero ℂ_[p] w i),
      Option.forall.2 ⟨by simp, fun a => by simpa using h (.inr a)⟩⟩
  have (e : E) : ∃ P : MvPolynomial (Option H) ℂ_[p], aeval (·.elim B.gen (algebraMap H E)) P = e ∧ ∀ a, algebraMap H E a = e → P = X (some a) := by
    by_cases h : ∃ a, algebraMap H E a = e
    · obtain ⟨a, rfl⟩ := h; exact ⟨X (some a), by simp⟩
    obtain ⟨Q, rfl⟩ := B.exists_eq_aeval' e
    exact ⟨∑ j ∈ .range (Q.natDegree + 1), X (some (Q.coeff j)) * X none ^ j, by simp [Polynomial.aeval_eq_sum_range, Algebra.smul_def], fun a e => (h ⟨a, e⟩).elim⟩
  choose s a b using this
  refine ⟨n, Sum.elim c id, fun e => aeval (fun a : Option H => X (a.elim (.inl ⟨0, pos⟩) .inr)) (s e), fun _ => rfl, fun K _ _ _ _ w h => ?_,
    fun x => by simp [b _ x rfl], fun i => ?_⟩
  · obtain ⟨τ, q⟩ := root ⟨0, pos⟩ K w h
    refine ⟨τ, fun e => Eq.trans ?_ (congrArg (τ.restrictScalars ℂ_[p]) (a e))⟩
    simp only [comp_aeval_apply, q]; rfl
  have r : Rep (Sum.elim c id) (fun _ : Unit => diff p H i) fun _ => (minpoly H B.gen).derivative.aeval B.gen := fun K _ _ _ _ w h =>
    (root i K w h).imp fun τ q _ => by
      have q : w (.inl i) = τ B.gen := by simpa using q none
      simp only [aeval_diff, h, ← map_mon, Sum.elim_inl, m, Polynomial.derivative_map, Polynomial.eval_map_algebraMap, q, Polynomial.aeval_algHom_apply]
  obtain ⟨d, d0, l⟩ := exists_between (norm_pos_iff.2 ((Algebra.IsSeparable.isSeparable H B.gen).aeval_derivative_ne_zero (minpoly.aeval H B.gen)))
  exact ⟨d, d0, by simpa [pm] using ((tendsto_nr _ (X ())).comp (r.tendsto fun _ => rfl)).eventually_const_le (u := d) (by simpa using l)⟩

theorem finite_inj {φ : Form ℂ_[p] H} (h : IsExactGerm (nr p (id : E → E)) k (φ.rename (algebraMap H E))) : IsExactGerm (nr p (id : H → H)) k φ := by
  obtain ⟨n, v, s, hv, r, e, sep⟩ := exists_model p H E
  have h := ex_ps thick (roots_mem thick) (r.tendsto hv) h
  rw [show ps s (φ.rename (algebraMap H E)) = ps (vietaMap ℂ_[p] H n) (φ.rename .inr) by simp only [rename_ps, ps_ps, aeval_X, e, vietaMap_inr]] at h
  obtain ⟨ω, dg, an, h⟩ := h
  obtain ⟨η, dg, an, t⟩ := trace thick sep dg an
  have : (Fintype.card (Equiv.Perm (Fin n)) : ℂ_[p]) • φ.rename (Sum.inr : H → Fin n ⊕ H) ∈ exs k (nr p v) := ⟨η, dg, an, eq_of_ps sep <| by
    filter_upwards [sym_congr h, d_congr thick t] with w a b
    simp only [sym_apply, map_sum, d_ps, ps_act] at a b
    rw [b, ← a, map_smul, map_smul, Finset.sum_const, Nat.cast_smul_eq_nsmul]; rfl⟩
  have := ex_ps thick thick.coord (tendsto_polyMap (w := (id : H → H)) (q := fun a => X (v a)) (.id _ _) (fun _ => rfl) (by simp))
    ((Submodule.smul_mem_iff _ (by simp)).1 this)
  rwa [← rename_ps, Form.rename_rename, show v ∘ .inr = id from _root_.funext hv, Form.rename_id] at this

theorem finite_surj [IsAlgClosed L] {ψ : Form ℂ_[p] E} (h : IsClosedGerm (nr p (id : E → E)) k ψ) {χ} (inv : ∀ τ : E →ₐ[H] L, IsExactGerm (nr p (id : L → L)) k (χ - ψ.rename τ)) :
    ∃ φ, IsClosedGerm (nr p (id : H → H)) k φ ∧ IsExactGerm (nr p (id : L → L)) k (χ - φ.rename (algebraMap H L)) := by
  obtain ⟨n, v, s, hv, r, -, sep⟩ := exists_model p H E
  have c := cl_ps thick (roots_mem thick) (r.tendsto hv) h
  obtain ⟨η, dg, an, t⟩ := trace thick sep c.1 c.2
  have cl : IsClosedGerm (nr p v) k η := ⟨dg, an, (eq_of_ps (η := 0) sep <| by
    filter_upwards [sym_congr (η := 0) (c.3.mono fun _ h => h.trans (map_zero _).symm), d_congr thick t] with w a b
    simp only [sym_apply, map_sum, d_ps] at a b
    rw [b, a]; simp).mono fun _ h => h.trans (map_zero _)⟩
  obtain ⟨w, hw⟩ := vietaMap_surjective ℂ_[p] fun a => algebraMap H L (v a)
  let π := (exs k (nr p (id : L → L))).mkQ
  have eq {a b} : IsExactGerm (nr p (id : L → L)) k (a - b) ↔ π a = π b := (Submodule.Quotient.eq (exs _ _)).symm
  have tp {q} := tendsto_polyMap (q := q) (v := v) (w := (id : L → L)) (IsScalarTower.toAlgHom ℂ_[p] H L) (by simp)
  have ev (P : MvPolynomial _ ℂ_[p]) : aeval id (aeval (fun a => (X (w a) : MvPolynomial L ℂ_[p])) P) = aeval w P := by simp only [comp_aeval_apply, aeval_X, id]
  have a : π ((ps (vietaMap ℂ_[p] H n) η).rename w) = π (η.rename (algebraMap H L ∘ v)) := by
    simp only [rename_ps, ps_ps]
    exact eq.1 (homotopy thick cl (tp (by simp)) _ fun i => by rw [ev, hw]; simp)
  have b (g) : π ((ps (act g) (ps s ψ)).rename w) = π χ := by
    obtain ⟨τ, q⟩ := r L _ fun a => (aeval_perm_vietaMap w g a).trans (hw a)
    simp only [eq.1 (inv τ), rename_ps, ps_ps]
    refine eq.1 (homotopy thick h (tendsto_polyMap (τ.restrictScalars ℂ_[p]) (norm_emb p τ) (by simp)) _ fun i => ?_)
    rw [ev, act, ← rename_eq_aeval, aeval_rename, q]; simp
  have e : π ((ps (vietaMap ℂ_[p] H n) η).rename w) = π ((sym (ps s ψ)).rename w) := by
    have : Tendsto (pm fun a => X (w a)) (nr p (id : L → L)) ((nr p v).comap (pm (vietaMap ℂ_[p] H n))) :=
      tendsto_comap_iff.2 ((tp fun a => (ev _).trans (hw a)).congr fun _ => _root_.funext fun _ => (eval_polyMap ..).symm)
    exact eq.1 (ex_of_null ((this.eventually t).mono fun _ h => by simp only [map_sub, rename_ps, ps_congr _ h, sub_self]))
  have cl := cl_ps thick thick.coord (tendsto_polyMap (w := (id : H → H)) (q := fun a => X (v a)) (.id _ _) (fun _ => rfl) (by simp)) cl
  rw [← rename_ps] at cl
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℂ_[p])⁻¹ • _, ⟨Submodule.smul_mem _ _ cl.1, Subalgebra.smul_mem _ cl.2 _, cl.3.mono fun _ h => by simp [h]⟩, eq.2 ?_⟩
  simp only [map_smul, Form.rename_rename, ← a, e, sym_apply, map_sum, b]
  simp [← Nat.cast_smul_eq_nsmul ℂ_[p]]

variable [Normal H L]
variable (H) in
theorem exists_retract {N} (m : N ∈ nr p (id : L → L)) (s : Finset L) : ∃ (E : Type) (_ : NormedField E) (_ : NormedAlgebra H E) (_ : Algebra ℂ_[p] E)
    (_ : IsScalarTower ℂ_[p] H E) (_ : FiniteDimensional H E) (ι : E →ₐ[H] L) (r : L → E), (∀ e, r (ι e) = e) ∧ (∀ a ∈ s, ι (r a) = a) ∧
    ∀ᶠ u in nr p (id : E → E), u ∘ r ∈ N := by
  choose r h using fun s : Finset L => (IntermediateField.adjoin H (s : Set L)).val.injective.hasLeftInverse
  have fix (s a) (m : a ∈ s) : (r s a).1 = a := congrArg Subtype.val (h s ⟨a, IntermediateField.subset_adjoin _ _ m⟩)
  have : Tendsto (fun s (P : MvPolynomial L ℂ_[p]) => ‖aeval (fun a => (r s a).1) P‖) atTop (𝓝 fun P => ‖aeval (id : L → L) P‖) :=
    tendsto_pi_nhds.2 fun P => tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop P.vars).mono fun s le =>
      congrArg norm (eval₂Hom_congr' rfl (fun a m _ => fix s a (le m)) rfl)
  obtain ⟨t, m, le⟩ := ((this.eventually ((AnalyticGerms₂.isOpen_nearTo N).mem_nhds m)).and (eventually_ge_atTop s)).exists
  let E := IntermediateField.adjoin H (t : Set L)
  refine ⟨E, inferInstance, ⟨fun c a => norm_smul_le c a.1⟩, inferInstance, inferInstance,
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _, E.val, r t, h t, fun a m => fix t a (le m),
    AnalyticGerms₂.tendsto_nearTo (Φ := (· ∘ r t)) |>.2 (fun P => ?_) m⟩
  convert tendsto_nr (id : E → E) (rename (r t) P) using 2
  · rw [eval_rename]
  · rw [aeval_rename]; exact congrArg norm (comp_aeval_apply (r t) (E.val.restrictScalars ℂ_[p]) P).symm

theorem alg_inj {φ : Form ℂ_[p] H} (h : IsExactGerm (nr p (id : L → L)) k (φ.rename (algebraMap H L))) : IsExactGerm (nr p (id : H → H)) k φ := by
  obtain ⟨ω, dg, an, h⟩ := h
  obtain ⟨N, m, ⟨an, h⟩, s, δ, S⟩ := thick.exists ((AnalyticGerms₂.forms_germs.1 an).and (eventually_smallSets_forall.2 h))
  obtain ⟨E, _, _, _, _, _, ι, r, e, -, m⟩ := exists_retract H m s
  refine finite_inj (E := E) ⟨_, AnalyticGerms₂.subst_deg (fun a => .X (r a)) dg, S.subst_mem an thick (fun _ => thick.coord _) m, m.mono fun u m => ?_⟩
  rw [show ⇑(algebraMap H E) = r ∘ algebraMap H L from _root_.funext fun a => by simp only [Function.comp, ← ι.commutes, e],
    ← Form.rename_rename, AnalyticGerms₂.rename_eq r, AnalyticGerms₂.d_subst, AnalyticGerms₂.val_subst, AnalyticGerms₂.val_subst]
  exact congrArg _ (congrArg _ (h _ m))

theorem alg_surj [IsAlgClosed L] {ψ} (h : IsClosedGerm (nr p (id : L → L)) k ψ) (inv : ∀ σ : Gal(L/H), IsExactGerm (nr p (id : L → L)) k (ψ.rename σ - ψ)) :
    ∃ φ, IsClosedGerm (nr p (id : H → H)) k φ ∧ IsExactGerm (nr p (id : L → L)) k (ψ - φ.rename (algebraMap H L)) := by
  obtain ⟨N, n, ⟨an, cl⟩, s, δ, S⟩ := thick.exists ((AnalyticGerms₂.forms_germs.1 h.2).and (eventually_smallSets_forall.2 h.3))
  obtain ⟨E, _, _, _, _, _, ι, r, -, e, m⟩ := exists_retract H n s
  refine finite_surj (E := E) ⟨AnalyticGerms₂.subst_deg (fun a => .X (r a)) h.1, S.subst_mem an thick (fun _ => thick.coord _) m, m.mono fun u m => ?_⟩ fun τ => ?_
  · simp [AnalyticGerms₂.d_subst, AnalyticGerms₂.val_subst, cl (fun a => u (r a)) m]
  obtain ⟨σ, c⟩ : ∃ σ : Gal(L/H), ∀ e, σ (ι e) = τ e := by
    let _ := ι.toRingHom.toAlgebra
    have := IsScalarTower.of_algHom ι
    exact ⟨.ofBijective (τ.liftNormal L) (AlgHom.normal_bijective ..), τ.liftNormal_commutes L⟩
  have a := ex_ps thick thick.coord (tendsto_polyMap (w := (id : L → L)) (q := fun a => X (σ a)) (σ.toAlgHom.restrictScalars ℂ_[p])
    (pt_unique (H := H) (.of (σ.toAlgHom.restrictScalars ℂ_[p])) (by simp)) (by simp))
    (S.near_id an h.1 cl (σ := fun a => .X (ι (r a))) thick n (fun _ => thick.coord _) fun a m => by simp [e a m, S.pos])
  have a : IsExactGerm _ _ _ := (exs k _).sub_mem a (inv σ)
  simpa [← rename_ps, ← AnalyticGerms₂.rename_eq, Form.rename_rename, Function.comp_def, c] using a
end ArtinSoluble.L.BerkovichSpaces.Desc
