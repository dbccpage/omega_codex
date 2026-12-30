import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Chains.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Lat
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K n → W)} {f : GA K n → W}

theorem mem {x : GA K n} : x ∈ lat p n S ↔ part Sᶜ x ∈ cong p K n := .rfl
theorem part_mem (x : GA K n) : part S x ∈ lat p n S := by simp [mem, part_part]
theorem of_cong {x : GA K n} (h : x ∈ cong p K n) : x ∈ lat p n S := part_mem_cong _ h

variable [Fact p.Prime]

theorem isOpen : IsOpen (lat p n S : Set (GA K n)) := isOpen_cong.preimage (continuous_part Sᶜ)

theorem eventually (a : GA K n) : ∀ᶠ x in 𝓝 1, ∀ y, a⁻¹ * (x * y) ∈ lat p n S ↔ a⁻¹ * y ∈ lat p n S :=
  (((IsTopologicalGroup.continuous_conj a⁻¹).tendsto' 1 1 (by simp)).eventually (isOpen.mem_nhds (lat p n S).one_mem)).mono fun x e y => by
    rw [← (lat p n S).mul_mem_cancel_left (y := a⁻¹ * y) e]; simp [mul_assoc]

theorem cut_mem (h : f ∈ coef S (cong p K n) π) (a : GA K n) : (fun x => if a⁻¹ * x ∈ lat p n S then f x else 0) ∈ coef S (cong p K n) π := by
  refine coef_pointwise h (fun x w => if a⁻¹ * x ∈ lat p n S then w else 0) (by simp) (fun u m x => ?_)
    ((eventually (p := p) (S := S) a).mono fun x e y => by simp only [e]) fun x g m => ?_
  · simp only [← mul_assoc, Subgroup.mul_mem_cancel_right _ (of_cong (part_mem_cong _ m))]
  · simp only [← mul_assoc, Subgroup.mul_mem_cancel_right _ (part_mem _)]
    split_ifs
    exacts [m, π.zero_mem]

theorem finite (h : f ∈ coef S (cong p K n) π) : ∃ T : Finset (GA K n ⧸ lat p n S), ∀ x, f x ≠ 0 → (x : GA K n ⧸ lat p n S) ∈ T := by
  obtain ⟨T, k⟩ := coef_finite h (isOpen (p := p) (S := S))
  refine ⟨T.image (↑), fun x ne => ?_⟩
  obtain ⟨t, m, e⟩ := k x ne
  exact Finset.mem_image.2 ⟨t, m, QuotientGroup.eq.2 (by simpa [mem, part_part] using e)⟩

variable [Algebra ℤ_[p] R] {g : GA K 1 → R}

theorem wt_one (t) : X.wt S (fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ)) t = 1 := by simp [Side.wt]

theorem ps_eq (h : g ∈ X.ps R S fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ)) {x y} (e : x⁻¹ * y ∈ lat p 1 S) : g y = g x := by
  obtain ⟨l, rfl⟩ := mul_left_surjective x y
  simp only [inv_mul_cancel_left] at e
  have a := h.2.1 _ e (x * part S l)
  have b := h.1 x l (fun _ => X.cls l) (fun i j _ => by
    rw [show Cx.diag (fun _ => X.cls l) = X.nat l from ?_, X.nat_nat]
    ext i j : 2
    obtain rfl := Subsingleton.elim 0 i; obtain rfl := Subsingleton.elim 0 j
    simp [val_diag, Side.cls]) 1
  simp only [part_part, Set.inter_self, mul_assoc, part_mul_compl] at a
  simpa [wt_one, part_part, a] using b

theorem ind_mem (a : GA K 1) : (fun x => if a⁻¹ * x ∈ lat p 1 S then 1 else 0) ∈ X.ps R S fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ) := by
  refine ⟨fun x b t _ y => ?_, fun u m x => ?_, (eventually (p := p) (S := S) a).mono fun x e y => by simp only [e], _,
    (isCompact_cong (p := p)).image (continuous_const_mul (part Sᶜ a)), fun x k => if_neg fun e => k ⟨_, e, by simp⟩⟩
  · simp only [wt_one, ← mul_assoc, Subgroup.mul_mem_cancel_right _ (part_mem _), Units.val_one, one_smul]
  · simp only [← mul_assoc, Subgroup.mul_mem_cancel_right _ (of_cong (part_mem_cong _ m))]

theorem isCo_mass : (X.one S (1 : (Af K)ˣ →* Rˣ)).IsCo fun s f => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ lat p 1 S, f x.out else 0 := by
  have fi {g} (h : g ∈ X.ps R S fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ)) : (Function.support fun x : GA K 1 ⧸ lat p 1 S => g x.out).Finite :=
    let ⟨T, t⟩ := finite h; T.finite_toSet.subset fun x k => by simpa using t _ k
  refine ⟨by simp, fun s => ⟨fun f m g k => ?_, fun r f m => ?_⟩, fun s f _ k => ?_, fun γ s f m _ => ?_⟩
  · split_ifs
    exacts [finsum_add_distrib (fi m) (fi k), by simp]
  · split_ifs
    exacts [(smul_finsum' r (fi m)).symm, by simp]
  · simp [show ∀ x, f x = 0 from fun x => k x fun _ _ => .inr (.inr trivial)]
  · rw [List.length_map, ← finsum_comp_equiv (MulAction.toPerm (X.emb γ))]
    refine if_congr .rfl (finsum_congr fun x => ps_eq m (QuotientGroup.eq.1 ?_)) rfl
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk]
    simp

theorem mass_ind (a : GA K 1) (s) : mass R X S (Sys.of _ s fun x => if a⁻¹ * x ∈ lat p 1 S then 1 else 0) = if s.length = 1 then 1 else 0 := by
  refine (isCo_mass.desc_of (ind_mem a)).trans (if_congr .rfl ?_ rfl)
  simp only [← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [finsum_eq_single _ (a : GA K 1 ⧸ lat p 1 S) fun x k => if_neg k.symm, if_pos rfl]

end ArtinAllFields.Zeta.Lat
