import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} (s : D.Seed) {v : Place p}

theorem κ_ge (D : Setting p) : 3 ≤ D.basic.κ := by have := Nat.le_of_dvd D.κ_pos D.dvd_κ; have := Nat.pow_le_pow_left D.seven_le 2; omega
theorem w_dvd (h : v ∈ pPlaces p) (j t) : (D.basic.κ : ℤ) ∣ s.w v j t := (s.w_range v h t).elim fun e k => by simp [k, Basic.wt, Basic.top, ← sub_mul]
theorem w_le (h : v ∈ pPlaces p) (j t) : |s.w v j t| ≤ D.basic.top := (s.w_range v h t).elim fun e k => by
  have := Nat.mul_le_mul_right D.basic.κ (Nat.le_of_lt_succ (e j).2)
  rw [k, Basic.wt, Basic.top, abs_le, ← Nat.cast_mul]; rw [mul_assoc] at this; omega
theorem w_gap (h : v ∈ pPlaces p) {i j} (n : j ≠ i) (t) : s.w v i t + 2 ≤ s.w v j t ∨ s.w v j t + 2 ≤ s.w v i t := (s.w_range v h t).elim fun e k => by
  have := κ_ge D
  have := Int.natAbs_le_of_dvd_ne_zero ((w_dvd s h j t).sub (w_dvd s h i t)) (sub_ne_zero.2 (by simpa [k, Basic.wt, D.κ_pos.ne', Fin.val_inj]))
  omega
theorem w_big (h : v ∈ pPlaces p) {i j} (a : ∃ t, s.w v i t ≠ D.basic.top) (b : ¬ ∃ t, s.w v j t ≠ D.basic.top) (t) : s.w v i t + 2 ≤ s.w v j t := by
  have := w_gap s h (i := i) (j := j) (fun e => b (e ▸ a)) t
  have := le_of_abs_le (w_le s h i t)
  have := not_exists.1 b t; omega
theorem w_unique (h : v ∈ pPlaces p) : {j | ∃ t, s.w v j t ≠ D.basic.top}ᶜ.Subsingleton := fun i a j b => by_contra fun n => by
  have := w_gap s h n true; have := not_exists.1 a true; have := not_exists.1 b true; omega
theorem w_opp {g} (h : g ∉ D.B.LimitFieldOfE) {i j} (a : ∃ t, s.w (D.B.place g) i t ≠ D.basic.top) (b : ∃ t, s.w (D.B.place g) j t ≠ D.basic.top) (n : j ≠ i) :
    ∃ t, s.w (D.B.place g) i t + 2 ≤ s.w (D.B.place g) j t ∧ s.w (D.B.place g) j (!t) + 2 ≤ s.w (D.B.place g) i (!t) := by
  have o := s.opposite (D.c • D.B.place g) ⟨D.c * g⁻¹, by
    rw [D.E_eq]; exact (Subgroup.mul_mem_iff_of_index_two D.B.index_EL_eq_two).2 (iff_of_false (D.E_eq ▸ D.c_notMem_E) (inv_mem_iff.not.2 h)), by simp [D.v_eq, Base.place, mul_smul]⟩
  have m := D.B.place_mem g
  generalize D.B.place g = v at *
  have c : ∀ j t, s.w (D.c • v) (-j) t = -s.w v j (!t) := fun j t => by simpa using s.w_c v m j (!t)
  obtain ⟨k, e⟩ : ∃ k, ∀ j, (∃ t, s.w v j t ≠ D.basic.top) → s.w (D.c • v) (-j) true + s.w (D.c • v) (-j) false = k :=
    o.elim (fun h => ⟨0, fun _ _ => h _⟩) fun ⟨i, x, y⟩ => ⟨_, fun j ⟨t, n⟩ => y _ fun e => n (by simpa [← e, c] using x (!t))⟩
  have x := e i a; have y := e j b; have := w_gap s m n true
  simp only [c, Bool.exists_bool, Bool.not_true, Bool.not_false] at x y ⊢; omega

variable {B : Base p} {K L : LimitField p} {g : 𝔾 p}
theorem crys (e : B = D.B) (le : K ≤ D.K) (m : g ∈ B.E₀) (j) (u : (B.fld K g)ˣ) (h : ‖u.1‖ = 1) :
    (s.ψ j (B.dec g (art _ u))).1 = ∏ σ : Emb p (B.fld K g), σ u ^ s.w (B.place g) j (side σ) := by subst e; exact s.crys K le g m j u h
theorem dec_K1 (le : K ≤ D.K) (x : (B.fld K g).fixingSubgroup) : B.dec g x ∈ D.K1 :=
  D.K1_split _ (B.place_mem g) ⟨B.mem_D.2 ⟨_, rfl⟩, D.K_galois.le (le (B.loc K g x).2)⟩
variable (B g) in
def vertex (le : K ≤ D.K) (j : ZMod p) : (B.fld K g).fixingSubgroup →ₜ* (PadicAlgCl p)ˣ :=
  (s.char j).comp ⟨((B.dec g).toMonoidHom.comp (Subgroup.subtype _)).codRestrict D.K1.toSubgroup (dec_K1 le), ((B.dec g).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem generic (e : B = D.B) (le : K ≤ D.K) (m : g ∈ B.E₀) {i j} (ne : i ≠ j) (u : (B.fld K g)ˣ) (h : u.1 = p) {N : ℕ} (k : ℤ) (N0 : N ≠ 0) :
    ((s.ψ i (B.dec g (art _ u))).1 / s.ψ j (B.dec g (art _ u))) ^ N ≠ (p : PadicAlgCl p) ^ k := fun q => by
  subst e
  obtain ⟨η, v, one, inj⟩ := s.generic K le g m (u ^ N)
  have p0 := hp.out.pos
  have : ∀ j, ∃ c : ℚ, 0 < c ∧ algebraMap _ ℂ_[p] ((s.ψ j (D.B.dec g (art _ u))).1 ^ N) = D.B.ι (η j * c) := fun j => by
    obtain ⟨c, c0, e⟩ : ∃ c : ℚ, 0 < c ∧ ∏ σ : Emb p (D.B.fld K g), σ (u ^ N).1 ^ s.w (D.B.place g) j (side σ) = c :=
      ⟨∏ σ : Emb p (D.B.fld K g), ((p : ℚ) ^ N) ^ s.w (D.B.place g) j (side σ), Finset.prod_pos fun _ _ => by positivity, by simp [h]⟩
    refine ⟨c, c0, ?_⟩
    rw [map_mul, v, e, PadicComplex.coe_eq, map_div₀, map_ratCast, map_ratCast, div_mul_cancel₀ _ (by simp [c0.ne'])]
    exact congrArg (algebraMap _ ℂ_[p] ·.1) (map_pow (onUnits (vertex s D.B g le j)) u N).symm
  choose c c0 e using this
  rw [div_pow, div_eq_iff (by simp)] at q
  replace q : η i * c i = η j * ((p : ℚ) ^ k * c j : ℚ) := D.B.ι.injective (by rw [← e, q, map_mul, e]; simp; ring)
  have := congrArg norm q
  simp only [norm_mul, one, one_mul, Complex.norm_ratCast, ← Rat.cast_abs, Rat.cast_inj] at this
  rw [abs_of_pos (c0 i), abs_of_pos (mul_pos (by positivity) (c0 j))] at this
  refine ne (inj ?_ (mul_right_cancel₀ (Rat.cast_ne_zero.2 (c0 i).ne') (this ▸ q)))
  rw [Units.val_pow_eq_pow_val, norm_pow, h, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one N0).ne

theorem map_conj {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [CommGroup G] [TopologicalSpace G] (χ : Γ →ₜ* G) (a g) : χ (a * g * a⁻¹) = χ g := by simp
theorem loc_range (x : K.toSubgroup) : x.1 ∈ (B.place g).D ↔ ∃ s, B.loc K g s = x :=
  B.mem_D.trans ⟨fun ⟨s, e⟩ => ⟨⟨s, (B.fixingSubgroup_fld K g).ge (show B.dec g s ∈ K.toSubgroup from e ▸ x.2)⟩, Subtype.ext e⟩, fun ⟨s, e⟩ => ⟨s, congrArg Subtype.val e⟩⟩
theorem unitsIn_eq {G : Type} [CommGroup G] [TopologicalSpace G] (π : K.toSubgroup →ₜ* G) :
    unitsIn π (pPlaces p) = .closure {x | ∃ (u : B.PrimesAboveP K) (g : u.K.fixingSubgroup), HasDeg g.1 0 ∧ π (B.loc K u.emb g) = x} := by
  refine le_antisymm (iSup₂_le fun w h => Subgroup.map_le_iff_le_comap.2 fun x (m : x.1 ∈ w.I) => Subgroup.subset_closure ?_)
    ((Subgroup.closure_le _).2 fun x ⟨u, g, d, e⟩ => Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem (B.place_mem u.emb) ⟨_, B.dec_mem_I.2 d, e⟩))
  obtain ⟨u, a, k, rfl⟩ := (B.isReps K).surj w h
  lift a to K.toSubgroup using k
  replace m : (a⁻¹ * x * a).1 ∈ (B.place u.emb).I := Place.mem_I_smul.1 m
  obtain ⟨s, e⟩ := (loc_range _).1 (Place.I_le_D _ m)
  rw [← e] at m; exact ⟨u, s, B.dec_mem_I.1 m, by simp [e]⟩

variable {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
theorem wt_below (le : L ≤ K) (χ : K.toSubgroup →ₜ* Cˣ) (η : L.toSubgroup →ₜ* Cˣ) (e : ∀ x, η x = χ ⟨x, le x.2⟩) {a} (h : B.pr K g = B.pr K a) (σ : Emb p (B.fld L g)) :
    ∃ τ : Emb p (B.fld K a), wt (B.comp g η) σ = wt (B.comp a χ) τ := by
  rw [wt_norm (B.comp g χ) (IntermediateField.inclusion (B.fld_mono le g)) (B.comp g η)
    (onUnits_res (B.fld_mono le g) _ _ fun s t q => (e _).trans (congrArg χ (Subtype.ext (congrArg (B.dec g) q.symm))))]
  generalize σ.comp (IntermediateField.inclusion (B.fld_mono le g)) = τ
  obtain ⟨s, x, m, q⟩ := B.pr_eq_iff_exists_mul.1 h
  have d : ∀ t, B.dec a (s * t * s⁻¹) = x⁻¹ * B.dec g t * x⁻¹⁻¹ := fun t => by simp [q, B.dec_apply, mul_assoc]
  have f : (B.fld K g).map s.toAlgHom = B.fld K a := by
    refine SetLike.ext (s.surjective.forall.2 fun y => s.injective.mem_set_image.trans ?_)
    simp only [Base.fld, SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    refine (IntermediateField.mem_fixedField_iff _ y).trans ((MulAut.conj s).toEquiv.forall_congr fun t => imp_congr ?_ (by simp))
    change B.dec g t ∈ K ↔ B.dec a (s * t * s⁻¹) ∈ K
    rw [d, inv_inv, mul_mem_cancel_right m, mul_mem_cancel_left (inv_mem m)]
  obtain ⟨i, k⟩ : ∃ i : B.fld K g ≃ₐ[ℚ_[p]] B.fld K a, ∀ y, (i y).1 = s y := ⟨((B.fld K g).equivMap s.toAlgHom).trans (IntermediateField.equivOfEq f), fun _ => rfl⟩
  refine ⟨τ.comp i.symm.toAlgHom, Eq.trans (congrArg _ (by ext; simp)) (wt_equiv (B.comp a χ) i (B.comp g χ) (fun u => (onUnits_conj s f _ _ (fun t r q => ?_) u _ (k _)).symm) _)⟩
  exact (congrArg χ (Subtype.ext ((congrArg (B.dec a) q).trans (d t)))).trans (map_conj χ ⟨x, m⟩⁻¹ (B.loc K g t))
end ArtinSoluble.L.Crys.WideLevels
