import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ Γ' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] (χ : S.LevelClassGroup →ₜ* Γ) (μ : Iwasawa O S.LevelClassGroup)

scoped instance cnl : CA.IsCNL (Iwasawa O Γ) := {}

theorem pull_of (g) : (((Pt.univ O Γ).pull χ).chr g : Iwasawa O Γ) = of O (χ g) := push_of χ g
theorem shift_of (g) : shift χ (of O g) = algebraMap (Iwasawa O Γ) _ (of O (χ g)) * of _ g := by rw [shift, Pt.taylor_of, pull_of]
theorem shift_algebraMap (a : O) : shift χ (algebraMap O (Iwasawa O S.LevelClassGroup) a) = algebraMap (Iwasawa O Γ) _ (algebraMap O _ a) :=
  (taylor_algebraMap _ a).trans (congrArg _ ((push O χ).commutes a))
theorem aug_shift : aug _ _ (shift χ μ) = push O χ μ := Pt.aug_taylor _ μ
theorem map_shift (φ : Γ →ₜ* Γ') : mapCoeff _ (push O φ).toRingHom (shift χ μ) = shift (φ.comp χ) μ := by
  rw [shift, shift, ← Pt.pull_pull]; exact (RingHom.congr_fun (Pt.taylor_map _ _) μ).symm
theorem shift_of_mem (g) : shift χ (of O g) - 1 ∈ maximalIdeal (Iwasawa (Iwasawa O Γ) S.LevelClassGroup) := by
  rw [Iwasawa.maximalIdeal_eq, mem_adicIdeal, map_sub, map_one, aug_shift, push_of]; exact of_mem _
theorem shift_mapCoeff_padicIntHom_eq_taylor (ζ : S.Λ) : shift χ (mapCoeff _ (padicIntHom p O) ζ) = ((Pt.univ O Γ).pull χ).zp.taylor ζ := by
  refine RingHom.congr_fun (ringHom_ext' (F := (shift χ).comp (mapCoeff _ (padicIntHom p O))) (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) fun g => ?_) ζ
  · rw [RingHom.comp_apply, mapCoeff_of]; exact shift_of_mem χ g
  · rw [padicIntHom_unique (algebraMap ℤ_[p] S.Λ), map_padicIntHom₂, map_padicIntHom₂]
  · rw [RingHom.comp_apply, mapCoeff_of, shift_of, Pt.taylor_of, Pt.character_padicIntPoint, pull_of]

theorem primitive_shift (h : Iwasawa.IsPrimitive μ) : Iwasawa.IsPrimitive (shift χ μ) := by
  have : IsLocalHom (aug O Γ).toRingHom := ⟨isLocalHom_aug.1⟩
  rw [← isPrimitive_mapCoeff (aug O Γ).toRingHom, ← RingHom.comp_apply, Iwasawa.eq_id (F := RingHom.comp _ _)]
  exacts [h, by simp [shift_algebraMap], by simp [shift_of]]

theorem integ_shift {l : S.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) : integ (shift χ μ) l = integ (mapCoeff _ (algebraMap O _) μ) fun g => of O (χ g) * l g := by
  have : IsLocalHom ((Pt.univ O Γ).pull χ) := ⟨(isLocalHom_push χ).1⟩
  rw [shift, h.integ_taylor, show ((Pt.univ O Γ).pull χ).comp (algebraMap O _) = algebraMap O _ from (push O χ).comp_algebraMap]
  simp only [pull_of]
theorem letter_mul {l : S.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) : IsLetter fun g => of O (χ g) * l g := (isLetter_of.comp χ).mul h
theorem integ_shift_inv {l : S.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) : integ (shift χ μ) (fun g => of O (χ g)⁻¹ * l g) = integ (mapCoeff _ (algebraMap O _) μ) l :=
  (integ_shift χ μ (l := fun g => of O (χ g)⁻¹ * l g) (letter_mul χ⁻¹ h)).trans (by simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])

def dv (l : S.LevelClassGroup → O) (g : S.LevelClassGroup) : Iwasawa O Γ := l g • of O (χ g)⁻¹
theorem dividedLetter_eq (l : S.LevelClassGroup → O) : dv χ l = fun g => of O (χ g)⁻¹ * (algebraMap O (Iwasawa O Γ) ∘ l) g := funext fun _ => (Algebra.smul_def ..).trans (mul_comm ..)
theorem isLetter_dividedLetter {l : S.LevelClassGroup → O} (h : IsLetter l) : IsLetter (dv χ l) := by rw [dividedLetter_eq]; exact letter_mul χ⁻¹ (h.map (algebraMap O (Iwasawa O Γ)))
theorem integ_shift_dividedLetter {l : S.LevelClassGroup → O} (h : IsLetter l) : integ (shift χ μ) (dv χ l) = algebraMap O _ (integ μ l) := by
  rw [dividedLetter_eq, integ_shift_inv χ μ (h.map _), h.integ_map]
theorem conv_shift_dividedLetter {l : S.LevelClassGroup → O} (h : IsLetter l) : conv (shift χ μ) (dv χ l) = dv χ (conv μ l) := funext fun g => by
  have k : IsLetter fun x => l (g * x) := by simpa only [mul_comm] using h.translate g
  rw [conv, show (fun x => dv χ l (g * x)) = of O (χ g)⁻¹ • dv χ fun x => l (g * x) from funext fun x => by simp [dv, mul_comm],
    (isLetter_dividedLetter χ k).integ_smul, integ_shift_dividedLetter χ μ k, dividedLetter_eq]; rfl

variable (O) in
theorem exists_twist : ∃ τ : Iwasawa (Iwasawa O Γ) S.LevelClassGroup →+* Iwasawa (Iwasawa O Γ) S.LevelClassGroup, (∀ χ' μ, τ (shift χ' μ) = shift (χ' / χ) μ) ∧
    ∀ ν f, S.IsFn f → integ ν (divBy O χ f) = S.int (τ ν) f := by
  obtain ⟨x, a, b⟩ := exists_ringHom (.id (Iwasawa O Γ)) (maximalIdeal _) (PComplete.mem_maximalIdeal p _) ((of O).comp χ⁻¹.toMonoidHom) fun _ => of_mem _
  replace b (g) : (Pt.chr x g : Iwasawa O Γ) = of O (χ g)⁻¹ := b g
  have : IsLocalHom x := ((local_hom_TFAE x).out 1 4).2 <| Iwasawa.maximalIdeal_eq.le.trans <|
    sup_le (Ideal.map_le_iff_le_comap.2 fun y m => by rwa [Ideal.mem_comap, Ideal.mem_comap, a])
      (augIdeal_le.2 fun g _ => by rw [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, b]; exact of_mem _)
  refine ⟨Pt.taylor x, fun χ' => RingHom.congr_fun (ringHom_ext' (F' := (Pt.taylor x).comp (shift χ')) (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (shift_of_mem (χ' / χ)) (fun c => ?_) fun g => ?_).symm, fun ν f hf => ?_⟩
  · rw [RingHom.comp_apply, shift_algebraMap, shift_algebraMap, taylor_algebraMap, a]; rfl
  · rw [RingHom.comp_apply, shift_of, shift_of, map_mul, taylor_algebraMap, a, Pt.taylor_of, b, ← mul_assoc, RingHom.id_apply, ← map_mul, ← map_mul, div_eq_mul_inv]; rfl
  · rw [Fld.Lev.int, ← integral_padicIntHom_comp _ hf.continuous, (isLetter_padicIntHom_comp hf.continuous).integ_taylor, show x.comp (algebraMap _ _) = _ from RingHom.ext a, mapCoeff_id]
    exact congrArg _ (funext fun g => by rw [b, divBy, Algebra.smul_def, map_padicIntHom₂, mul_comm]; rfl)

theorem exists_eigen {δ : S.Tor N →ₜ* Γ} {𝔰 : Ideal (Iwasawa O Γ)} [pr : 𝔰.IsPrime] (seed : S.IsSeedPt (𝔰.comap (push O δ)))
    (hμ : Associated μ (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta)) (i : Fin N) : ∃ c : ℤ_[p], ∃ η ∈ S.homs (ZMod p),
    integ (∏ j < i, shift (δ.comp (S.glob j)) μ) (divBy O (δ.comp (S.glob i)) fun g => c + (η g).val) ∉ 𝔰 := by
  obtain ⟨τ, a, b⟩ := exists_twist O (δ.comp (S.glob i))
  obtain z | pos := i.1.eq_zero_or_pos
  · refine ⟨1, 0, zero_mem _, ?_⟩
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, ← Pi.one_def]
    rw [Finset.prod_eq_one fun j m => by have := Finset.mem_Iio.1 m; omega, b _ _ isFn_one, int_one, map_one, map_one]
    exact pr.one_notMem
  obtain ⟨j, lt, l, un⟩ := seed.seed i pos
  have ra (k ζ) : ζ ∈ S.ratios (𝔰.comap (push O δ)) k i ↔ push O (δ.comp (S.glob k) / δ.comp (S.glob i)) (mapCoeff _ (padicIntHom p O) ζ) ∈ 𝔰 := by
    rw [Sd.mem_ratios, Ideal.mem_comap, push_push, show δ.comp (S.glob k / S.glob i) = δ.comp (S.glob k) / δ.comp (S.glob i) by
      ext g; simp only [div_eq_mul_inv]; exact map_mul_inv δ _ _]
  obtain ⟨η, hη, ne⟩ : ∃ η ∈ S.homs ℤ_[p], S.zetaMul η ∉ S.ratios (𝔰.comap (push O δ)) j i := by
    obtain ⟨η, h, η', h', m⟩ := l.exists_minor
    contrapose! m
    exact sub_mem (Ideal.mul_mem_right _ _ (m η h)) (Ideal.mul_mem_right _ _ (m η' h'))
  have h : PadicInt.toZMod ∘ η ∈ S.homs (ZMod p) := ⟨fun a b => by simp [hη.1], fun g hg => by simp [hη.2 g hg]⟩
  have cg {x y} (d : (p : Iwasawa O Γ) ∣ x - y) (m : x ∈ 𝔰) : y ∈ 𝔰 :=
    (𝔰.sub_mem_iff_right m).1 (𝔰.mem_of_dvd d (map_natCast (push O δ) p ▸ seed.eis_le p_mem_eis))
  refine ⟨0, _, h, fun m => ?_⟩
  obtain ⟨u, rfl⟩ := hμ.symm
  simp only [zero_add, b _ _ (isFn_val h), map_prod, a] at m
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Iio.2 lt), map_mul, mul_assoc] at m
  replace m := cg (der_mul _ _ h) m
  rw [aug_shift, 𝔰.add_mem_iff_left (𝔰.mul_mem_right _ ((ra _ _).1 l.zeta_mem))] at m
  obtain m | m := pr.mem_or_mem m
  · replace m := cg (der_toZMod _ hη) m
    rw [shift_mapCoeff_padicIntHom_eq_taylor, ← apply_zetaMul (isFn_of_mem hη)] at m
    exact ne ((ra _ _).2 m)
  · have v (χ : S.LevelClassGroup →ₜ* Γ) : push O χ u ∉ 𝔰 := 𝔰.notMem_of_isUnit (u.isUnit.map _)
    simp only [map_mul, map_prod, aug_shift, pr.mul_mem_iff_mem_or_mem, pr.prod_mem_iff, v, false_or, or_false, Finset.mem_erase, Finset.mem_Iio] at m
    obtain ⟨k, e, m⟩ := m
    exact e.1 (un k e.2 ((ra _ _).2 m))

variable (Pa : Patched E O)
theorem comp_lower : χ.comp (lower (le_refl S)) = χ := by ext g; rw [← S.toCl_out g]; exact congrArg χ (Sd.lower_toCl le_rfl _)
theorem tail_zero (δ : S.Tor N →ₜ* Γ) (i : Fin N) :
    Pa.tail δ le_rfl 0 = Pa.tail δ le_rfl (i + 1) * (shift (δ.comp (S.glob i)) (Pa.katz S) * ∏ j < i, shift (δ.comp (S.glob j)) (Pa.katz S)) := by
  simp only [Patched.tail, comp_lower]
  rw [Finset.mul_prod_Iio_eq_prod_Iic (f := fun j => shift (δ.comp (S.glob j)) (Pa.katz S)), ← Finset.prod_union (by simp [Finset.disjoint_left])]
  exact Finset.prod_congr (by ext; simp; omega) fun _ _ => rfl
theorem tail_top (δ : S.Tor N →ₜ* Γ) (le : S ≤ T) : Pa.tail δ le N = 1 := Finset.prod_eq_one fun i m => absurd (Finset.mem_filter.1 m).2 i.2.not_ge
theorem tail_succ (δ : S.Tor (n + 1) →ₜ* Γ) (le : S ≤ T) {k} (h : k ≤ n) :
    Pa.tail δ le k = Pa.tail (δ.comp (S.trunc n)) le k * shift ((δ.comp (S.glob (Fin.last n))).comp (lower le)) (Pa.katz T) := by
  have (i : Fin n) : (δ.comp (S.trunc n)).comp (S.glob i) = δ.comp (S.glob i.castSucc) := by ext; exact congrArg δ (trunc_emb i _)
  simp only [Patched.tail, Finset.prod_filter, Fin.prod_univ_castSucc, this, Fin.val_last, if_pos h, Fin.val_castSucc]
theorem tail_trunc (δ : S.Tor (n + 1) →ₜ* Γ) (le : S ≤ T) {k} (h : k ≤ n) : Pa.tail δ le k = Pa.tail (δ.comp (S.trunc n)) le k * Pa.tail δ le n := by
  rw [tail_succ Pa δ le h, tail_succ Pa δ le le_rfl, tail_top, one_mul]
theorem map_tail (δ : S.Tor N →ₜ* Γ) (le : S ≤ T) (φ : Γ →ₜ* Γ') (k) : mapCoeff _ (push O φ).toRingHom (Pa.tail δ le k) = Pa.tail (φ.comp δ) le k :=
  (map_prod ..).trans (Finset.prod_congr rfl fun _ _ => map_shift ..)

section
variable (φ : Γ →ₜ* Γ') {l : S.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l)
scoped instance local_push : IsLocalHom (push O φ).toRingHom := ⟨(isLocalHom_push φ).1⟩
include h
theorem letter_push : IsLetter (push O φ ∘ l) := h.map (push O φ).toRingHom
theorem integ_push (ν) : integ (mapCoeff _ (push O φ).toRingHom ν) (push O φ ∘ l) = push O φ (integ ν l) := h.integ_map ν (push O φ).toRingHom
theorem conv_push (ν) : conv (mapCoeff _ (push O φ).toRingHom ν) (push O φ ∘ l) = push O φ ∘ conv ν l := funext fun g => by
  rw [conv_eq (letter_push φ h), Function.comp_apply, conv_eq h, ← integ_push φ h, map_mul, mapCoeff_of]
end

end ArtinAllFields.CyclicPatchedModules.PolarWords
