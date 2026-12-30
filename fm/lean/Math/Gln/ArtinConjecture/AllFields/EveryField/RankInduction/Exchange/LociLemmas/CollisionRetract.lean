import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.FrameChanges
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.LocalCocycles
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [Algebra O R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ} {v : WildPrime D.K} {j : Fin n}

section
variable (v j)
def ea : Fin (n + 1) := if up v.1 then j.castSucc else j.succ
def ec : Fin (n + 1) := if up v.1 then j.succ else j.castSucc
def NonCollisionIndices (u : WildPrime D.K) : Set ℕ := {i | ¬ (u = v ∧ i = j)}
def extra (P : Loc D.K n R) : Ideal R := .span {r | ∃ g : Dec v.1, r = P.δ v g j.castSucc - P.δ v g j.succ ∨ ↑g ∈ Tors v.1 ∧ ∃ i k, r = ((P.c v g).y - 1) i k}
variable (W) in
def squash (u : WildPrime D.K) (i : Fin (n + 1)) : Fin (n + 1) := if u = v ∧ (i = j.castSucc ∨ i = j.succ) then if W v j = none then j.succ else j.castSucc else i
def bas : LocBasis v.1 := (nonempty_locBasis D.f1 v.2).some

theorem edge : ea v j = j.castSucc ∧ ec v j = j.succ ∨ ea v j = j.succ ∧ ec v j = j.castSucc := by unfold ea ec; split_ifs <;> simp
theorem ea_ne_ec : ea v j ≠ ec v j := by rcases edge v j with h | h <;> simp [h, Fin.ext_iff]
theorem not_out : ¬ Out (up v.1) (ea v j) (ec v j) := by unfold ea ec Out; split_ifs <;> simp [Fin.lt_def]
theorem across_edge {z} : Across z (ea v j) (ec v j) ↔ j.1 ∈ z := by
  have (i : ℕ) : ((ea v j).1 ≤ i ↔ i < (ec v j).1) ↔ i = j := by rcases edge v j with h | h <;> simp only [h, Fin.val_succ, Fin.val_castSucc] <;> omega
  simp only [Across, this, exists_eq_right]
theorem squash_ec_eq_squash_ea : squash W v j v (ec v j) = squash W v j v (ea v j) := by rcases edge v j with h | h <;> simp [h, squash]

def em (d : Fin (n + 1) → B) (x : B) : Mat n B := .diagonal d + .single (ea v j) (ec v j) x
end

section
variable {d d' : Fin (n + 1) → B} {x x' : B} {i k : Fin (n + 1)}
@[simp] theorem em_diag : em v j d x i i = d i := by
  rw [em, Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _ fun h => ea_ne_ec v j (h.1.trans h.2.symm)]; simp
@[simp] theorem em_edge : em v j d x (ea v j) (ec v j) = x := by simp [em, ea_ne_ec]
@[simp] theorem em_one : em v j (fun _ => (1 : B)) 0 = 1 := by simp [em]
theorem em_zero (ne : i ≠ k) (h : ea v j = i → ec v j = k → x = 0) : em v j d x i k = 0 := by simpa [em, ne, Matrix.single_apply] using h
theorem em_mul : em v j d x * em v j d' x' = em v j (fun i => d i * d' i) (d (ea v j) * x' + x * d' (ec v j)) := by
  simp only [em, mul_add, add_mul, Matrix.diagonal_mul_diagonal, Matrix.single_mul_single_of_ne _ _ _ _ (ea_ne_ec v j).symm]
  ext i k
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply]
  split_ifs with h
  · rw [h.1, h.2]; ring
  · simp
theorem map_em (f : B →ₐ[O] R) : f (em v j d x i k) = em v j (fun i => f (d i)) (f x) i k := by simp [em, Matrix.diagonal_apply, Matrix.single_apply, apply_ite f]
theorem em_tri {u} (h : u ≠ v → x = 0) : em v j d x ∈ tri n B (up u.1) := fun i k o =>
  em_zero (by rintro rfl; simp [Out] at o) (by rintro rfl rfl; exact h (by rintro rfl; exact not_out _ _ o))
theorem em_cut {z} (h : j.1 ∈ z → x = 0) (a : Across z i k) : em v j d x i k = 0 :=
  em_zero (Fin.ne_of_val_ne (FlaggedLoci.across_ne a)) (by rintro rfl rfl; exact h ((across_edge v j).1 a))
end

theorem Sat.eq_em {P : Loc D.K n R} {f : R →ₐ[O] B} (s : Sat W Z P f) (hZ : ∀ u, NonCollisionIndices v j u ⊆ Z u) (u g) :
    (P.c u g).y.map f = em v j (fun i => f (P.δ u g i)) (f ((P.c u g).y (ea v j) (ec v j))) := Matrix.ext fun i k => by
  by_cases ne : i = k; · simp [ne, s.chr]
  by_cases e : ea v j = i ∧ ec v j = k; · simp [← e.1, ← e.2]
  rw [em_zero ne fun a b => (e ⟨a, b⟩).elim]
  by_contra z
  obtain rfl : u = v := by_contra fun h => let ⟨m, _, a⟩ := FlaggedLoci.across_univ (Fin.val_ne_of_ne ne); z (s.cut u g i k ⟨m, hZ u fun k => h k.1, a⟩)
  have o := mt (s.tri u g i k) z
  have c (m) (h : m ≠ j.1) : ¬ (i.1 ≤ m ↔ m < k.1) := fun a => z (s.cut u g i k ⟨m, hZ u fun k => h k.2, a⟩)
  have := c i; have := c k; have := c (i - 1); have := c (k - 1)
  unfold Out at o; unfold ea ec at e
  split_ifs at o e <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at e <;> omega

theorem extra_le {P : Loc D.K n R} {f : R →ₐ[O] B} : extra v j P ≤ RingHom.ker f ↔
    ∀ g, f (P.δ v g j.castSucc) = f (P.δ v g j.succ) ∧ (↑g ∈ Tors v.1 → ∀ i k, f ((P.c v g).y i k) = (1 : Mat n B) i k) := by
  refine ⟨fun l g => ⟨by simpa [sub_eq_zero] using l (Ideal.subset_span ⟨g, .inl rfl⟩), fun t i k => by
    simpa [sub_eq_zero, Matrix.one_apply] using l (Ideal.subset_span ⟨g, .inr ⟨t, i, k, rfl⟩⟩)⟩, fun h => Ideal.span_le.2 ?_⟩
  rintro _ ⟨g, rfl | ⟨t, i, k, rfl⟩⟩
  · simp [(h g).1]
  · simp [(h g).2 t, Matrix.one_apply]

variable (O) in
def lin (x : Fin (v.1.place.locDeg D.K.G + 1) → B) (g : Dec v.1) : B := ∑ i, algebraMap O B (padicIntHom p O ((bas v).l i g).toAdd) * x i
theorem lin_mul (x : _ → B) (g h : Dec v.1) : lin O x (g * h) = lin O x g + lin O x h := by simp [lin, add_mul, Finset.sum_add_distrib]
theorem lin_tors (x : _ → B) {g : Dec v.1} (t : ↑g ∈ Tors v.1) : lin O x g = 0 := by simp [lin, Pres.hom_tors _ t]
theorem lin_cont [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (x : _ → B) : IsCont B (lin O (v := v) x) :=
  .sum _ fun i _ => (IsCont.padic hp ((algebraMap O B).comp (padicIntHom p O)) (continuous_toAdd.comp (map_continuous ((bas v).l i)))).mul (.const _)
theorem p_mem [IsCNL B] {σ} (f : Ser O σ →ₐ[O] B) [IsLocalHom f] : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) ((FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc.1 _ (by rwa [map_natCast]))

variable (O W Z v j) in
abbrev collisionLocalIdeal : Ideal (𝕃 O D.K n) := (cnd W Z).loc O n ⊔ extra v j (uL O D.K n)

theorem exists_quot [IsCNL O] {σ} (I : Ideal (Ser O σ)) [IsCNL (_ ⧸ I)] : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : Ser O σ →ₐ[O] B),
    IsLocalHom f ∧ Function.Surjective f ∧ RingHom.ker f = I := ⟨_ ⧸ I, _, _, ‹_›, mkₐ O I, FlaggedLoci.local_mk _, mk_surjective, ker_mk _⟩
theorem exists_lift {A : Type} [CommRing A] {f : R →ₐ[O] B} (s : Function.Surjective f) (g : R →+* A) (l : RingHom.ker f ≤ RingHom.ker g) : ∃ h : B →+* A, ∀ r, h (f r) = g r :=
  ⟨_, f.toRingHom.liftOfSurjective_comp_apply s ⟨g, l⟩⟩

variable (fr : W v j = none ∨ W v (j + 1) = none)
include fr

variable (Z) in
theorem exists_pt [IsCNL B] (f : 𝕃 O D.K n →ₐ[O] B) [IsLocalHom f] (l : (cnd W Z').loc O n ≤ RingHom.ker f) (x : ∀ u : WildPrime D.K, Fin (u.1.place.locDeg D.K.G + 1) → B)
    (m : ∀ u i, x u i ∈ maximalIdeal B) : ∃ f' : 𝕃 O D.K n →ₐ[O] B, collisionLocalIdeal O W Z v j ≤ RingHom.ker f' ∧ (∀ r ∈ fixed n O D, f' r = f r) ∧
    (∀ u g i, f' ((uL O D.K n).δ u g i) = f ((uL O D.K n).δ u g (squash W v j u i))) ∧ ∀ u g i k, f' (((uL O D.K n).c u g).y i k) =
      em v j (fun i => f ((uL O D.K n).δ u g (squash W v j u i))) (if u = v ∧ j.1 ∉ Z u then f ((uL O D.K n).δ u g (squash W v j u (ea v j))) * lin O (x u) g else 0) i k := by
  obtain ⟨y, hy⟩ : ∃ y : ∀ u : WildPrime D.K, Dec u.1 →* Mat n B, ∀ u g, y u g =
      em v j (fun i => FlaggedLoci.chr l u (squash W v j u i) g) (if u = v ∧ j.1 ∉ Z u then FlaggedLoci.chr l u (squash W v j u (ea v j)) g * lin O (x u) g else 0) := by
    refine ⟨fun u => ⟨⟨fun g => em v j (fun i => FlaggedLoci.chr l u (squash W v j u i) g) (if u = v ∧ j.1 ∉ Z u then FlaggedLoci.chr l u (squash W v j u (ea v j)) g * lin O (x u) g else 0),
      by simp [lin]⟩, fun g h => ?_⟩, fun _ _ => rfl⟩
    simp only [em_mul, map_mul, lin_mul]
    refine congrArg _ ?_
    split_ifs with k
    · obtain rfl := k.1; rw [squash_ec_eq_squash_ea]; ring
    · simp
  obtain ⟨f', _, l', fx, e⟩ := exists_redo l (Z' := Z) (squash W v j) y (fun u g => hy u g ▸ em_tri fun h => if_neg fun k => h k.1) (by simp [hy])
    (fun u i k => by
      simp only [hy, em, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply]
      refine .add ?_ ?_ <;> split_ifs
      exacts [FlaggedLoci.chr_cont l _ _, .const _, (FlaggedLoci.chr_cont l _ _).mul (lin_cont (p_mem f) _), .const _, .const _])
    (fun u g i k h => by
      simp only [hy, em, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.single_apply, zero_add]
      split_ifs
      exacts [Ideal.mul_mem_left _ _ (sum_mem fun i _ => Ideal.mul_mem_left _ _ (m u i)), zero_mem _, zero_mem _])
    (fun u i h e => by
      unfold squash; split_ifs with a b
      · rcases a with ⟨rfl, rfl | rfl⟩; exacts [by simp [b] at e, e]
      · rcases a with ⟨rfl, rfl | rfl⟩; exacts [e, by simp [fr.resolve_left b] at e]
      · exact e) fun u g i k a => hy u g ▸ em_cut (fun h => if_neg fun k => k.2 h) a
  have d (u g i) : f' ((uL O D.K n).δ u g i) = f ((uL O D.K n).δ u g (squash W v j u i)) := by rw [← FlaggedLoci.y_diag l', e, hy, em_diag]; rfl
  refine ⟨f', sup_le l' (extra_le.2 fun g => ⟨by simp [d, squash], fun t i k => ?_⟩), fx, d, fun u g i k => by rw [e, hy]; rfl⟩
  have o (i) : FlaggedLoci.chr l v i g = 1 := ((FlaggedLoci.isLoc l).chr v i).tors g t
  simp [e, hy, o, lin_tors _ t]

theorem isRegularLocalRing_quotient_cloc (ok : (cnd W Z).Valid n) (hZ : ∀ u, NonCollisionIndices v j u ⊆ Z u) [IsCNL (_ ⧸ collisionLocalIdeal O W Z v j)] : IsRegularLocalRing (_ ⧸ collisionLocalIdeal O W Z v j) := by
  have sm := ok.smooth_diag (O := O) D.f1
  have := sm.isCompleteNoetherianLocal_quotient₄
  have := FlaggedLoci.reg_of_regAt (sm.regAt FlaggedLoci.reg_coef)
  obtain ⟨A, _, _, _, f, L, s, k⟩ := exists_quot ((cnd W Z).diag.loc O n)
  obtain ⟨B, _, _, _, f', _, s', k'⟩ := exists_quot (collisionLocalIdeal O W Z v j)
  have : IsRegularLocalRing A := .of_ringEquiv ((Ideal.quotEquivOfEq k.symm).trans (Ideal.quotientKerAlgEquivOfSurjective s).toRingEquiv)
  suffices IsRegularLocalRing B from .of_ringEquiv ((Ideal.quotEquivOfEq k'.symm).trans (Ideal.quotientKerAlgEquivOfSurjective s').toRingEquiv).symm
  obtain ⟨l, ex⟩ := sup_le_iff.1 k'.ge
  rw [extra_le] at ex
  have sq (u g i) : f' ((uL O D.K n).δ u g (squash W v j u i)) = f' ((uL O D.K n).δ u g i) := by
    unfold squash; split_ifs with a
    iterate 2 rcases a with ⟨rfl, rfl | rfl⟩ <;> simp only [(ex g).1]
    rfl
  let ι := Σ u : WildPrime D.K, Fin (u.1.place.locDeg D.K.G + 1)
  have : IsCNL (MvPowerSeries ι A) := {}
  let c := (IsScalarTower.toAlgHom O A (MvPowerSeries ι A)).comp f
  have : IsLocalHom c := ⟨fun r u => L.1 r (MvPowerSeries.isUnit_constantCoeff _ u)⟩
  obtain ⟨φ, φ0, φ1, -, φ2⟩ := exists_pt Z (Z' := fun _ => .univ) fr c (fun r m => (congrArg _ (RingHom.mem_ker.1 (k.ge m))).trans (map_zero (algebraMap A _)))
    (fun u i => .X ⟨u, i⟩) fun u i h => by simpa using MvPowerSeries.isUnit_constantCoeff _ h
  obtain ⟨ε, ε0, ε1, ε2, -⟩ := exists_pt (fun _ => .univ) fr f' l 0 fun _ _ => zero_mem _
  let X (u g) := FlaggedLoci.chr l u (ea v j) g⁻¹ * f' (((uL O D.K n).c u g).y (ea v j) (ec v j))
  obtain ⟨π, π1, π2⟩ : ∃ π : MvPowerSeries ι A →ₐ[O] B, (∀ r, π (c r) = ε r) ∧ ∀ a : ι, π (.X a) = X a.1 ((bas a.1).g a.2) := by
    obtain ⟨θ, h⟩ := exists_lift s ε.toRingHom (k.le.trans (le_sup_left.trans ε0))
    let _ := θ.toAlgebra
    have := FlaggedLoci.analyticLocalRing_of_isLocalHom f'
    obtain ⟨π, e⟩ := exists_eval (R := A) (maximalIdeal B) (fun a : ι => X a.1 ((bas a.1).g a.2)) fun a => Ideal.mul_mem_left _ _ (by
      simpa [uL, Loc.of, ElementCoordinate.of, ea_ne_ec] using (Ser.isLocalHom_iff f').1 ‹_› _)
    have h (r) : π (c r) = ε r := (π.commutes _).trans (h r)
    exact ⟨⟨π, fun a => by simpa using h (algebraMap O _ a)⟩, h, e⟩
  have inv (g) : FlaggedLoci.chr l v (ea v j) g * FlaggedLoci.chr l v (ea v j) g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hX : ∀ g, X v g - lin O (fun i => X v ((bas v).g i)) g = 0 := by
    refine hom_zero ((((FlaggedLoci.chr_cont l _ _).comp continuous_inv).mul (FlaggedLoci.y_cont l _ _ _)).sub (lin_cont (p_mem f') _)) (fun g h => ?_) (bas v)
      (fun i => by simp [lin, (bas v).dual, X]) fun g t => by simp [lin_tors _ t, (ex g).2 t, ea_ne_ec, X]
    have e := congr($(FlaggedLoci.y_mul l v g h) (ea v j) (ec v j))
    rw [(sat_loc l).eq_em hZ v g, (sat_loc l).eq_em hZ v h, em_mul, em_edge, ← sq v h, squash_ec_eq_squash_ea, sq, Matrix.map_apply, ← FlaggedLoci.chr_apply l, ← FlaggedLoci.chr_apply l] at e
    have : X v (g * h) = X v g + X v h := by linear_combination (norm := (simp only [X, e, mul_inv_rev, map_mul]; ring)) X v h * inv g + X v g * inv h
    rw [lin_mul, ← add_sub_add_comm]; exact congrArg (· - _) this
  have E : f' = π.comp φ := loc_ext l (W' := W) (Z' := Z) (fun r m => (congrArg π (φ0 (Ideal.mem_sup_left m))).trans (map_zero π))
    (fun r m => by rw [AlgHom.comp_apply, φ1 r m, π1, ε1 r m]) fun u g i k => by
      rw [← Matrix.map_apply (f := f'), (sat_loc l).eq_em hZ]
      simp only [AlgHom.comp_apply, φ2, map_em, π1, ε2, sq]
      refine congrArg (em v j _ · i k) ?_
      split_ifs with h
      · obtain rfl := h.1
        simp only [lin, sub_eq_zero] at hX
        simp only [lin, map_mul, map_sum, AlgHom.commutes, π1, π2, ε2, sq, ← hX]
        rw [← FlaggedLoci.chr_apply l, ← mul_assoc, inv, one_mul]
      · rw [map_zero]; exact (sat_loc l).cut _ _ _ _ ((across_edge v j).2 (by_contra fun n => n (hZ u fun k => h ⟨k.1, n⟩)))
  obtain ⟨θ, h⟩ := exists_lift s' φ.toRingHom (k'.le.trans φ0)
  have sec : Function.RightInverse θ π := s'.forall.2 fun r => by rw [h, E]; rfl
  have := FlaggedLoci.reg_retract (le_maximalIdeal (RingHom.ker_ne_top π)) (θ.comp π.toRingHom) (fun r (m : π r = 0) => by simp [m]) fun r => by simp [sec _]
  exact .of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective sec.surjective).toRingEquiv

end ArtinAllFields.EF.RankInduction₂.LociLemmas
