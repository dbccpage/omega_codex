import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
noncomputable section
open scoped Classical Pointwise
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Fv)
open Topology
namespace ArtinAllFields.Top
open Cx
variable {p N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K)

def idele (v : Pl K) : (AdelicSymplecticBasics.Fv K v)ˣ →* (Af K)ˣ :=
  Matrix.GeneralLinearGroup.det.comp ((ArithmeticGroupCohomology.localToAdelicGL (ι := Unit) v).comp (Matrix.GeneralLinearGroup.scalar Unit))

def charsOf [Fact p.Prime] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) : Chars K N R := fun v i =>
  (Units.coeHom R).comp ((δ (if v ∈ X.P then i.rev else i) * Cx.eps p Set.univ R ^ (i.rev : ℕ)).comp (idele v))

theorem PrincipalSeries₂.val_idele (v : Pl K) (u) : (idele v u).val = AutomorphicRepresentationsGL.upd v 1 u.val := Matrix.det_unique _

theorem ev_idele_self (v : Pl K) (u) : ev v (idele v u).val = u.val := by rw [PrincipalSeries₂.val_idele]; exact AutomorphicRepresentationsGL.ev_update_self _ _ _

theorem ev_idele_of_ne {v w : Pl K} (h : w ≠ v) (u) : ev w (idele v u).val = 1 := by rw [PrincipalSeries₂.val_idele]; exact AutomorphicRepresentationsGL.ev_update_ne h _ _

namespace PrincipalSeries₂
variable {v w : Pl K} {S : Finset (Pl K)}

theorem cu_idele_eq_self (u) : cu v (idele v u) = u := Units.ext (ev_idele_self v u)
theorem cu_idele_eq_one_of_ne (h : w ≠ v) (u) : cu w (idele v u) = 1 := Units.ext (ev_idele_of_ne h u)

theorem unitComponent_prod_idele (u : ∀ v : Pl K, (Fv K v)ˣ) : cu w (∏ v ∈ S, idele v (u v)) = if w ∈ S then u w else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem w h fun v _ n => cu_idele_eq_one_of_ne n.symm _, cu_idele_eq_self]
  · exact Finset.prod_eq_one fun v m => cu_idele_eq_one_of_ne (ne_of_mem_of_not_mem m h).symm _

theorem part_eq_prod (x : (Af K)ˣ) : part (S : Set (Pl K)) x = ∏ v ∈ S, idele v (cu v x) := unitComponent_ext fun w => by rw [unitComponent_prod_idele, unitComponent_part]; simp

theorem part_idele (T : Set (Pl K)) (u) : part T (idele v u) = if v ∈ T then idele v u else 1 := unitComponent_ext fun w => by
  rcases eq_or_ne w v with rfl | c
  · by_cases h : w ∈ T <;> simp [unitComponent_part, h]
  · by_cases h : v ∈ T <;> simp [unitComponent_part, h, cu_idele_eq_one_of_ne c]

def reversalMatrix₅ : Matrix (Fin N) (Fin N) (Af K) := Fin.revPerm.toPEquiv.toMatrix

theorem reversalMatrix_conj (A : Matrix (Fin N) (Fin N) (Af K)) : reversalMatrix₅ * A * reversalMatrix₅ = A.submatrix Fin.rev Fin.rev := by
  rw [reversalMatrix₅, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem reversalMatrix_mul_self : (reversalMatrix₅ * reversalMatrix₅ : Matrix (Fin N) (Fin N) (Af K)) = 1 := by
  simpa using (reversalMatrix_conj (K := K) (N := N) 1).trans (Matrix.submatrix_one _ Fin.rev_injective)

def w₀ : GA K N := ⟨reversalMatrix₅, reversalMatrix₅, reversalMatrix_mul_self, reversalMatrix_mul_self⟩

theorem w₀_sq : (w₀ * w₀ : GA K N) = 1 := Units.ext reversalMatrix_mul_self

theorem contra_w₀ : contra (w₀ : GA K N) = w₀ := Units.ext (PEquiv.toMatrix_symm _).symm

theorem contra_contra (g : GA K N) : contra (contra g) = g := Units.ext rfl

theorem cmp_contra (g : GA K N) (i j) : (localComponentGL v (contra g)).val i j = (localComponentGL v g)⁻¹.val j i := rfl

theorem contra_congr {g h : GA K N} (e : localComponentGL v g = localComponentGL v h) : localComponentGL v (contra g) = localComponentGL v (contra h) :=
  Units.ext (Matrix.ext fun i j => by rw [cmp_contra, cmp_contra, e])

theorem cmp_nat (g : GA K N) : localComponentGL v (X.nat g) = if v ∈ X.P then localComponentGL v (contra g) else localComponentGL v g := cmp_mix _ _

theorem nat_nat (g : GA K N) : X.nat (X.nat g) = g := cmp_ext fun v => by
  by_cases h : v ∈ X.P
  · rw [cmp_nat, if_pos h, contra_congr ((cmp_nat X g).trans (if_pos h)), contra_contra]
  · simp [cmp_nat, h]

def modelCoordinateChange (g : GA K N) : GA K N := X.nat (g * part X.P w₀)

def fl : GA K N →* GA K N := X.nat.comp (MulAut.conj (part X.P w₀)⁻¹).toMonoidHom

theorem swap_mul_eq_swap_mul_flip (g h : GA K N) : modelCoordinateChange X (g * h) = modelCoordinateChange X g * fl X h := by simp [modelCoordinateChange, fl, mul_assoc]
theorem swap_mul_eq_nat_mul_swap (g h : GA K N) : modelCoordinateChange X (g * h) = X.nat g * modelCoordinateChange X h := by simp [modelCoordinateChange, mul_assoc]

theorem adelic_swap_swap (g : GA K N) : modelCoordinateChange X (modelCoordinateChange X g) = g := by
  have e : X.nat (part X.P (w₀ : GA K N)) = part X.P w₀ := cmp_ext fun v => by
    by_cases h : v ∈ X.P
    · rw [cmp_nat, if_pos h, contra_congr ((cmp_part _).trans (if_pos h)), contra_w₀, cmp_part, if_pos h]
    · simp [cmp_nat, h]
  rw [modelCoordinateChange, modelCoordinateChange, map_mul, nat_nat, e, mul_assoc, ← map_mul, w₀_sq, map_one, mul_one]

theorem adelic_flip_flip (g : GA K N) : fl X (fl X g) = g := by
  have := adelic_swap_swap X (1 * g)
  rwa [swap_mul_eq_swap_mul_flip, swap_mul_eq_swap_mul_flip, adelic_swap_swap, one_mul, one_mul] at this

theorem continuous_adelic_swap : Continuous (modelCoordinateChange X : GA K N → GA K N) := (continuous_nat X).comp (continuous_mul_const _)

variable {X}

theorem component_swap_of_notMem (h : v ∉ X.P) (g : GA K N) : localComponentGL v (modelCoordinateChange X g) = localComponentGL v g := by simp [modelCoordinateChange, cmp_nat, cmp_part, h]
theorem component_flip_of_notMem (h : v ∉ X.P) (g : GA K N) : localComponentGL v (fl X g) = localComponentGL v g := by simp [fl, cmp_nat, cmp_part, h]

theorem component_flip_val_of_mem (h : v ∈ X.P) (g : GA K N) (i j) : (localComponentGL v (fl X g)).val i j = (localComponentGL v g)⁻¹.val j.rev i.rev := by
  rw [fl, MonoidHom.comp_apply, cmp_nat, if_pos h, contra_congr (h := (w₀⁻¹ * g⁻¹ * w₀)⁻¹) (by simp [cmp_part, h, mul_assoc])]
  exact congrArg (ev v) (congr_fun₂ (reversalMatrix_conj g⁻¹.val) j i)

theorem cmpGL_fl_congr {g h : GA K N} (e : localComponentGL v g = localComponentGL v h) : localComponentGL v (fl X g) = localComponentGL v (fl X h) := by
  by_cases c : v ∈ X.P
  · exact Units.ext (Matrix.ext fun i j => by rw [component_flip_val_of_mem c, component_flip_val_of_mem c, e])
  · rwa [component_flip_of_notMem c, component_flip_of_notMem c]

theorem fl_part_comm (T : Set (Pl K)) (g : GA K N) : fl X (part T g) = part T (fl X g) := cmp_ext fun v => by
  rw [cmp_part]
  split_ifs with h
  · exact cmpGL_fl_congr (by simp [cmp_part, h])
  · exact (cmpGL_fl_congr (h := 1) (by simp [cmp_part, h])).trans (by simp)

theorem Tri.fl {g : GA K N} {t} (k : Tri (localComponentGL v g) t) (h : v ∈ X.P) : Tri (localComponentGL v (fl X g)) fun i => (t i.rev)⁻¹ :=
  ⟨fun i j l => (component_flip_val_of_mem h g i j).trans (k.inv.1 _ _ (Fin.rev_lt_rev.2 l)), fun i => (component_flip_val_of_mem h g i i).trans (k.inv.2 _)⟩

variable (X) in
def tt (t : Fin N → (Af K)ˣ) (v : Pl K) (i : Fin N) : (Fv K v)ˣ := cu v (t (if v ∈ X.P then i.rev else i))

theorem isTri_iff {b : GA K N} {t} : X.IsTri b t ↔ ∀ v : Pl K, Tri (localComponentGL v (fl X b)) (tt X t v) := by
  have e : X.IsTri b t ↔ ∀ (v : Pl K) i j, j ≤ i → (localComponentGL v b).val i j = (localComponentGL v (X.nat (diag t))).val i j :=
    ⟨fun h v i j l => congrArg (ev v) (h i j l), fun h i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => h v i j l⟩
  have c : contra (diag t) = diag t⁻¹ := Units.ext (Matrix.diagonal_transpose _)
  refine e.trans (forall_congr' fun v => ?_)
  unfold tt
  by_cases h : v ∈ X.P
  · simp only [cmp_nat, if_pos h, c, cmp_diag, ← tri_iff]
    exact ⟨fun k => by simpa using k.fl h, fun k => by simpa [adelic_flip_flip] using k.fl h⟩
  · simp only [cmp_nat, if_neg h, cmp_diag, ← tri_iff, component_flip_of_notMem h]

theorem P_le_wild : X.P ⊆ wild p K := by
  obtain ⟨_, _, -, -, e⟩ := X.quad
  rw [e]; exact fun _ h => h.1

theorem isBor_iff {χ : Chars K N R} {h : GA K N} {t} :
    (χ.on S fun _ => ⊤).IsBorelAt h t ↔ part (S : Set (Pl K))ᶜ h ∈ MaximalCompactSubgroup N K ∧ ∀ v ∈ S, Tri (localComponentGL v h) (t v) := by
  rw [mem_maximalCompactSubgroup_iff]
  refine ⟨fun k => ⟨fun v => ?_, fun v m => ⟨k.tri v m, fun i => (k.diag v m i).1⟩⟩,
    fun k => ⟨fun v (m : v ∉ S) => by simpa [cmp_part, m] using k.1 v, fun v m => (k.2 v m).1, fun v m i => ⟨(k.2 v m).2 i, trivial⟩⟩⟩
  rw [cmp_part]
  split_ifs with m
  exacts [k.off v m, one_mem _]

theorem pp (T : Set (Pl K)) (g : GA K N) : part T (part T g) = part T g := cmp_ext fun v => by simp +contextual [cmp_part]

theorem part_mem {g : GA K N} (h : g ∈ MaximalCompactSubgroup N K) (T : Set (Pl K)) : part T g ∈ MaximalCompactSubgroup N K := mem_maximalCompactSubgroup_iff.2 fun v => by
  rw [cmp_part]
  split_ifs
  exacts [mem_maximalCompactSubgroup_iff.1 h v, one_mem _]

variable {W : Type} [AddCommGroup W] [Module R W]

theorem ind_right {χ : Chars K N R} {F : GA K N → W} (hF : F ∈ (χ.on S fun _ => ⊤).ind W) {k} (m : k ∈ MaximalCompactSubgroup N K)
    (e : ∀ v ∈ S, localComponentGL v k = 1) (g) : F (g * k) = F g := by
  simpa using hF.2.1 k (fun _ _ => 1) (isBor_iff.2 ⟨part_mem m _, fun v h => e v h ▸ tri_one⟩) g

theorem fl_part_eq_of_forall_notMem {T : Set (Pl K)} (h : ∀ v ∈ T, v ∉ X.P) (g : GA K N) : fl X (part T g) = part T g := cmp_ext fun v => by
  by_cases c : v ∈ T
  · exact component_flip_of_notMem (h v c) _
  · simp [fl_part_comm, cmp_part, c]

theorem part_swap₂ {T : Set (Pl K)} (h : ∀ v ∈ T, v ∉ X.P) (g : GA K N) : part T (modelCoordinateChange X g) = part T g := cmp_ext fun v => by
  by_cases c : v ∈ T
  · simp [cmp_part, component_swap_of_notMem (h v c)]
  · simp [cmp_part, c]

theorem ind_smooth {c : Chr K N R} {F : GA K N → W} (hF : F ∈ c.ind W) : ∀ᶠ x in 𝓝 (1 : GA K N), ∀ g, F (x * g) = F g := by
  obtain ⟨l, b, C, hC, s⟩ := hF
  have k : ∀ᶠ x in 𝓝 (1 : GA K N), ∀ g ∈ C, F (x * g) = F g := hC.eventually_forall_of_forall_eventually fun g _ => by
    filter_upwards [(l.comp_continuous continuous_mul).eventually_eq (1, g), (l.comp_continuous continuous_snd).eventually_eq ((1 : GA K N), g)] with z a b
    exact a.trans ((congrArg F (one_mul g)).trans b.symm)
  replace k : ∀ᶠ x in 𝓝 (1 : GA K N), ∀ g, F g ≠ 0 → F (x * g) = F g := k.mono fun x k g n => by
    obtain ⟨h, t, B, m⟩ := s g n
    rw [← b h t B, mul_assoc, k _ m, b h t B]
  filter_upwards [k, (continuous_inv.tendsto' (1 : GA K N) 1 inv_one).eventually k] with x a b g
  by_cases n : F g = 0
  · by_contra ne
    exact ne (by simpa using (b (x * g) (n ▸ ne)).symm)
  · exact a g n

variable [Fact p.Prime] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem prod_charsOf (t : Fin N → (Af K)ˣ) : ∏ v ∈ S, ∏ i, charsOf X δ v i (tt X t v i) = ((X.wt S δ t)⁻¹ : Rˣ) := by
  simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, Finset.prod_inv_distrib, inv_inv,
    Pi.evalMonoidHom_apply, part_eq_prod, map_prod, Units.coe_prod]
  rw [Finset.prod_comm (t := S)]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h : v ∈ X.P
  · exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [charsOf, tt, Cx.eps, part_idele, h]
  · simp [charsOf, tt, Cx.eps, part_idele, h]

variable (hS : wild p K ⊆ S)
include hS

theorem off_P : ∀ v ∈ (S : Set (Pl K))ᶜ, v ∉ X.P := fun _ n m => n (hS (P_le_wild m))

theorem mem_ps {F : GA K N → W} (hF : F ∈ ((charsOf X δ).on S fun _ => ⊤).ind W) : (fun a => F (modelCoordinateChange X a)) ∈ X.ps W S δ := by
  refine ⟨fun x b t k a => ?_, fun u m a => ?_, ?_, ?_⟩
  · have B : ((charsOf X δ).on S fun _ => ⊤).IsBorelAt (fl X (part (S : Set (Pl K)) b)) (tt X t) := isBor_iff.2
      ⟨mem_maximalCompactSubgroup_iff.2 fun v => by by_cases c : v ∈ S <;> simp [fl_part_comm, cmp_part, c], fun v c => by simpa [fl_part_comm, cmp_part, c] using isTri_iff.1 k v⟩
    have := hF.2.1 _ _ B (modelCoordinateChange X (x * part (S : Set (Pl K)) a))
    dsimp only at this ⊢
    rw [← this, prod_charsOf, smul_smul, Units.mul_inv, one_smul, map_mul, ← mul_assoc, swap_mul_eq_swap_mul_flip, pp]
  · dsimp only
    rw [swap_mul_eq_swap_mul_flip, fl_part_eq_of_forall_notMem (off_P hS), ind_right hF (part_mem (cong_le p m) _) fun v c => by simp [cmp_part, c]]
  · filter_upwards [((continuous_nat X).tendsto' 1 1 (map_one _)).eventually (ind_smooth hF)] with x h a
    rw [swap_mul_eq_nat_mul_swap, h]
  · obtain ⟨C, hC, s⟩ := hF.2.2
    refine ⟨_, (hC.image (continuous_part (T := (S : Set (Pl K))ᶜ))).mul isCompact_maximalCompactSubgroup, fun a => not_imp_comm.1 fun n => ?_⟩
    obtain ⟨h, t, B, m⟩ := s _ n
    exact ⟨_, ⟨_, m, rfl⟩, _, inv_mem (isBor_iff.1 B).1, by simp [part_swap₂ (off_P hS)]⟩

theorem mem_ind {f : GA K N → W} (hf : f ∈ X.ps W S δ) : (fun g => f (modelCoordinateChange X g)) ∈ ((charsOf X δ).on S fun _ => ⊤).ind W := by
  obtain ⟨b, r, l, C, hC, s⟩ := hf
  refine ⟨IsLocallyConstant.comp_continuous ((IsLocallyConstant.iff_eventually_eq f).2 fun a => ?_) (continuous_adelic_swap X), fun h t B g => ?_,
    _, isCompact_maximalCompactSubgroup.mul hC, fun g n => ?_⟩
  · filter_upwards [((continuous_mul_const a⁻¹).tendsto' a 1 (mul_inv_cancel a)).eventually l] with x h
    simpa using h a
  · obtain ⟨m, k⟩ := isBor_iff.1 B
    obtain ⟨u, e⟩ : ∃ u : Fin N → (Af K)ˣ, ∀ v, tt X u v = fun i => if v ∈ S then t v i else 1 :=
      ⟨fun i => ∏ v ∈ S, idele v (t v (if v ∈ X.P then i.rev else i)), fun v => funext fun i => by
        rw [tt, unitComponent_prod_idele]; by_cases c : v ∈ X.P <;> simp [c]⟩
    have T : X.IsTri (fl X (part (S : Set (Pl K)) h)) u := isTri_iff.2 fun v => by
      by_cases c : v ∈ S <;> simp [adelic_flip_flip, e, cmp_part, c, k, tri_one]
    have e₁ := b (modelCoordinateChange X g) _ _ T 1
    have e₂ := r _ (mem_cong (Fact.out : p.Prime).ne_zero m fun v c => (cmp_part _).trans (if_neg (not_not.2 (hS c))))
    have e₃ : ∏ v ∈ S, ∏ i, charsOf X δ v i (t v i) = ((X.wt S δ u)⁻¹ : Rˣ) := by
      rw [← prod_charsOf]; exact Finset.prod_congr rfl fun v c => by simp [e, c]
    simp only [one_mul, map_one, mul_one, fl_part_comm, pp] at e₁ e₂ ⊢
    rw [swap_mul_eq_swap_mul_flip, ← part_mul_compl (S : Set (Pl K)) h, map_mul, fl_part_eq_of_forall_notMem (off_P hS), ← mul_assoc, e₂, fl_part_comm, e₁, e₃, smul_smul, Units.inv_mul, one_smul]
  · choose b t k m using fun v : Pl K => exists_tri (Loc.isTame_units_adic v) (localComponentGL v g)
    obtain ⟨h, e⟩ := exists_cmp S b
    have o : part (S : Set (Pl K))ᶜ h = 1 := cmp_ext fun v => by simp +contextual [cmp_part, e]
    refine ⟨h, t, isBor_iff.2 ⟨o ▸ one_mem _, fun v c => by simp [e, c, k]⟩, _, mem_maximalCompactSubgroup_iff.2 fun v => ?_, _, ?_, part_mul_compl (S : Set (Pl K)) _⟩
    · by_cases c : v ∈ S <;> simp [cmp_part, e, c, m]
    · rw [map_mul, o, mul_one, ← part_swap₂ (off_P (X := X) hS)]; exact not_imp_comm.1 (s _) n

theorem hecke_swap {χ : Chars K N R} {F : GA K N → W} (hF : F ∈ (χ.on S fun _ => ⊤).ind W) (hv : v ∉ S) (i : Fin N) :
    (fun a => hecke v i F (modelCoordinateChange X a)) = heckeT v (i + 1) fun a => F (modelCoordinateChange X a) := by
  have e (k : GL (Fin N) (Fv K v)) : fl X (localToAdelicGL v k) = localToAdelicGL v k := by
    simpa [part_single, cmp_loc_self] using fl_part_eq_of_forall_notMem (X := X) (T := {v}) (fun _ c => off_P hS _ (c ▸ hv)) (localToAdelicGL v k)
  rw [← hecke_eq]
  · funext a; simp only [hecke, swap_mul_eq_swap_mul_flip, e]
  · intro k m a
    rw [swap_mul_eq_swap_mul_flip, e, ind_right hF (loc_mem m) fun w c => cmp_loc_ne (ne_of_mem_of_not_mem c hv) _]

end ArtinAllFields.Top.PrincipalSeries₂
