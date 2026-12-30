import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeRankDefs
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeModel
open _root_.ArtinAllFields.Ch _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Op.EulerCycleRatio _root_.ArtinAllFields.Top.PrincipalSeries₂
open BorelIwasawa (standardFlagStabilizer)
open ArithmeticGroupCohomology (localComponentGL)
variable {p N : ℕ} [Fact p.Prime] {K O : Type} [Field K] [NumberField K] [CommRing O] [Algebra ℤ_[p] O] (X : Side p K) {S : Finset (Pl K)}
  {δ : Fin N → (Af K)ˣ →* Oˣ} {m : Pl K → Fin N → ℤ} (e : O →+* ℂ) (ξ : Top.Chars K N ℂ)

def borelDiagonalPart (b : standardFlagStabilizer p N (S : Set (Pl K))) := tt X (BorelIwasawa.tor X ⟨part (S : Set (Pl K)) b.1, b.2.1⟩)

def xi (b : standardFlagStabilizer p N (S : Set (Pl K))) : ℂ := ∏ v ∈ S, ∏ i, ξ v i (borelDiagonalPart X b v i)

theorem tri_cmpGL_dgs (b : standardFlagStabilizer p N (S : Set (Pl K))) (v) (c : v ∈ S) : Tri (localComponentGL v (fl X b.1)) (borelDiagonalPart X b v) := by
  have := isTri_iff.1 (BorelIwasawa.isTri_tor X ⟨part (S : Set (Pl K)) b.1, b.2.1⟩) v
  rwa [fl_part_comm, cmp_part, if_pos (Finset.mem_coe.2 c)] at this

theorem isBorelAt_dgs (hS : wild p K ⊆ S) (b : standardFlagStabilizer p N (S : Set (Pl K))) : (ξ.on S fun _ => ⊤).IsBorelAt (fl X b.1) (borelDiagonalPart X b) :=
  isBor_iff.2 ⟨by rw [← fl_part_comm, fl_part_eq_of_forall_notMem (off_P hS)]; exact cong_le p b.2.2, tri_cmpGL_dgs X b⟩

theorem of_isBor (hS : wild p K ⊆ S) {h : GA K N} {t} (B : (ξ.on S fun _ => ⊤).IsBorelAt h t) :
    ∃ b : standardFlagStabilizer p N (S : Set (Pl K)), b.1 = fl X h ∧ xi X ξ b = ∏ v ∈ S, ∏ i, ξ v i (t v i) := by
  obtain ⟨m, k⟩ := isBor_iff.1 B
  obtain ⟨u, e⟩ : ∃ u : Fin N → (Af K)ˣ, ∀ v, tt X u v = fun i => if v ∈ S then t v i else 1 :=
    ⟨fun i => ∏ v ∈ S, Top.idele v (t v (if v ∈ X.P then i.rev else i)), fun v => funext fun i => by
      rw [tt, unitComponent_prod_idele]; by_cases c : v ∈ X.P <;> simp [c]⟩
  have T : X.IsTri (part (S : Set (Pl K)) (fl X h)) u := isTri_iff.2 fun v => by
    by_cases c : v ∈ S <;> simp [fl_part_comm, adelic_flip_flip, e, cmp_part, c, k, tri_one]
  obtain ⟨o, T⟩ := (BorelIwasawa.isTri_iff_tor X).1 T
  refine ⟨⟨fl X h, BorelIwasawa.mem_stb_iff_part_mem.2 ⟨o, ?_⟩⟩, rfl, Finset.prod_congr rfl fun v c => ?_⟩
  · rw [← fl_part_comm, fl_part_eq_of_forall_notMem (off_P hS)]
    exact mem_cong (Fact.out : p.Prime).ne_zero m fun v c => (cmp_part _).trans (if_neg (not_not.2 (hS c)))
  · simp only [borelDiagonalPart, T, e, if_pos c]

theorem low_flip {l : GA K N} (h : HidaTheory.Low l) : HidaTheory.Low (fl X l) := fun i j le => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  change (localComponentGL v (fl X l)).val i j = _
  by_cases c : v ∈ X.P
  · have : Tri (localComponentGL v (contra l⁻¹)) 1 := tri_iff.2 fun i j le => by
      rw [cmp_contra, map_inv, inv_inv, cmp_val, h j i le]; simp [Top.PrincipalSeries₂.val_diag, Matrix.one_apply, eq_comm]
    have := tri_iff.1 this.inv i.rev j.rev (Fin.rev_le_rev.2 le)
    rw [map_inv, map_inv, inv_inv, cmp_contra] at this
    rw [component_flip_val_of_mem c, this]; simp [Matrix.one_apply]
  · rw [component_flip_of_notMem c, cmp_val, h i j le]

theorem xi_near (low : IsLow X δ m S) : ∃ V ∈ 𝓝 (1 : GA K N), ∀ b : standardFlagStabilizer p N (S : Set (Pl K)), part (S : Set (Pl K)) b.1 ∈ V → xi X (smooth X δ m e) b = 1 := by
  have near : ∀ᶠ t : Fin N → (Af K)ˣ in 𝓝 1, ∀ v ∈ S, ∀ i, smooth X δ m e v i (tt X t v i) = 1 := S.eventually_all.2 fun v c => eventually_all.2 fun i => by
    have : Continuous fun t : Fin N → (Af K)ˣ => tt X t v i := (Units.continuous_map (f := (ev v).toMonoidHom) (RestrictedProduct.continuous_eval v)).comp (continuous_apply _)
    refine (this.tendsto' 1 1 (map_one (cu v))).eventually (p := (smooth X δ m e v i · = 1)) ?_
    filter_upwards [low.near v c i, ((IsUltrametricDist.isOpen_sphere (0 : AdelicSymplecticBasics.Fv K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u a b
    rw [smooth_apply, a, mem_sphere_zero_iff_norm.1 b]; simp
  obtain ⟨V, n, h⟩ := (mem_nhds_subtype ..).1 (((BorelIwasawa.continuous_tor X).tendsto' 1 1 (map_one _)).eventually near)
  exact ⟨V, n, fun b m => Finset.prod_eq_one fun v c => Finset.prod_eq_one fun i _ => @h ⟨part (S : Set (Pl K)) b.1, b.2.1⟩ m v c i⟩

theorem xi_mem (L : Subfield ℂ) (h : ∀ o, e o ∈ L) (b : standardFlagStabilizer p N (S : Set (Pl K))) : xi X (smooth X δ m e) b ∈ L := by
  refine prod_mem fun v _ => prod_mem fun i _ => ?_
  rw [smooth_apply]
  refine mul_mem (h _) (zpow_mem ?_ _)
  rw [NumberField.FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  push_cast
  exact zpow_mem (natCast_mem ..) _

theorem chi_mul_xi {ι : ℚ_[p] →+* ℂ} (eι : ∀ a : ℤ_[p], e (algebraMap _ _ a) = ι a) (b : standardFlagStabilizer p N (S : Set (Pl K))) :
    e (BorelIwasawa.chi X S δ b) * xi X (smooth X δ m e) b = ∏ v ∈ S, ∏ i, ((‖(borelDiagonalPart X b v i).1‖ : ℂ) / ι (eps p .univ ℤ_[p] (Top.idele v (borelDiagonalPart X b v i))).1) ^ m v i := by
  have this (v i u) : smooth X δ m e v i u = e (Top.charsOf X δ v i u) * ((‖u.1‖ : ℂ) / ι (eps p .univ ℤ_[p] (Top.idele v u)).1) ^ m v i := by
    let E : Oˣ →* ℂ := e.toMonoidHom.comp (Units.coeHom O)
    rw [← eι]
    change E (δ _ _ * eps p .univ O (Top.idele v u) ^ ((i.rev : ℕ) - m v i : ℤ)) * _ =
      E (δ _ _ * eps p .univ O (Top.idele v u) ^ (i.rev : ℕ)) * (_ / E (eps p .univ O (Top.idele v u))) ^ _
    rw [zpow_sub, zpow_natCast, ← mul_assoc, E.map_mul, map_inv, map_zpow, div_zpow]; ring
  simp only [xi, this, Finset.prod_mul_distrib, ← map_prod e]
  rw [← mul_assoc, ← map_mul, show ∏ v ∈ S, ∏ i, Top.charsOf X δ v i (borelDiagonalPart X b v i) = (BorelIwasawa.chi X S δ b)⁻¹.1 from prod_charsOf _, Units.mul_inv, map_one, one_mul]

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeModel
