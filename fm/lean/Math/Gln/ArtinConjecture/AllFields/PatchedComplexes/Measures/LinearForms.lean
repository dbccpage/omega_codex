import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.RiemannSums
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
namespace ArtinAllFields.CyclicPatchedModules
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} {Λ Λ' G G' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] [CommGroup G] [TopologicalSpace G]
  [CommGroup G'] [TopologicalSpace G'] {l l' : G → Λ}

theorem isLetter_const (c : Λ) : IsLetter fun _ : G => c := fun _ => ⟨⊤, by simp⟩
theorem IsLetter.add (h : IsLetter l) (h' : IsLetter l') : IsLetter (l + l') := fun n => by
  obtain ⟨U, a⟩ := h n
  obtain ⟨V, b⟩ := h' n
  simp only [← Ideal.Quotient.eq] at a b ⊢
  exact ⟨U ⊓ V, fun g u m => by simp [a g u m.1, b g u m.2]⟩
theorem IsLetter.mul (h : IsLetter l) (h' : IsLetter l') : IsLetter (l * l') := fun n => by
  obtain ⟨U, a⟩ := h n
  obtain ⟨V, b⟩ := h' n
  simp only [← Ideal.Quotient.eq] at a b ⊢
  exact ⟨U ⊓ V, fun g u m => by simp [a g u m.1, b g u m.2]⟩
theorem IsLetter.smul (h : IsLetter l) (c : Λ) : IsLetter (c • l) := (isLetter_const c).mul h
theorem IsLetter.translate (h : IsLetter l) (a : G) : IsLetter fun g => l (g * a) := fun n =>
  (h n).imp fun _ H g u m => by simpa only [mul_right_comm g a] using H (g * a) u m
theorem IsLetter.comp (h : IsLetter l) (φ : G' →ₜ* G) : IsLetter (l ∘ φ) := fun n => by
  obtain ⟨V, a⟩ := h n
  obtain ⟨U, b⟩ := exists_level φ V
  exact ⟨U, fun g u m => by simpa using a (φ g) _ (b u m)⟩
theorem IsLetter.map (h : IsLetter l) (f : Λ →+* Λ') [IsLocalHom f] : IsLetter (f ∘ l) := fun n =>
  (h n).imp fun _ H g u m => by simpa using LetterLinearForms.map_pow_mem f (H g u m)
theorem LetterLinearForms.sub (h : IsLetter l) (h' : IsLetter l') : IsLetter (l - l') := by simpa [sub_eq_add_neg] using h.add (h'.smul (-1))
theorem LetterLinearForms.left (h : IsLetter l) (a : G) : IsLetter fun g => l (a * g) := by simpa only [mul_comm a] using h.translate a
theorem LetterLinearForms.sum {ι : Type} (s : Finset ι) {k : ι → G → Λ} (h : ∀ i, IsLetter (k i)) : IsLetter (∑ i ∈ s, k i) :=
  Finset.sum_induction _ _ (fun _ _ => IsLetter.add) (isLetter_const 0) fun i _ => h i

variable [hG : IsFiniteZpModule p G] (μ ν : Iwasawa Λ G)
include hG

theorem isLetter_of [PComplete p Λ] : IsLetter fun g : G => of Λ g := LetterLinearForms.of_adicCont LetterLinearForms.univ_cont
theorem isLetter_padicIntHom_comp [Fact p.Prime] [PComplete p Λ] {f : G → ℤ_[p]} (h : Continuous f) : IsLetter (padicIntHom p Λ ∘ f) := fun n =>
  (LetterLinearForms.exists_openSubgroup_pow_dvd_sub h n).imp fun _ H g u m => LetterLinearForms.mem_of_dvd (p := p) (by simpa using map_dvd (padicIntHom p Λ) (H g u m))

namespace IsLetter
variable (h : IsLetter l)
include h
theorem integ_spec (n : ℕ) (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → Λ) (e : ∀ g : G, l g - c g ∈ maximalIdeal Λ ^ n) :
    integ μ l - (proj U μ).coeff.sum (fun g a => a * c g) ∈ maximalIdeal Λ ^ n := LetterLinearForms.spec h μ n U c e
theorem integ_of (g : G) : integ (of Λ g) l = l g := by simpa using LetterLinearForms.dirac h 1 g
theorem integ_linear : IsLinearMap Λ fun μ => integ μ l := ⟨(LetterLinearForms.cont h).1, fun c μ => by
  rw [Algebra.smul_def]
  exact ((LetterLinearForms.cont h).shift (algebraMap Λ _ c)).eq ((LetterLinearForms.cont h).mul c) (fun a g => by simp only [← mul_assoc, ← map_mul, LetterLinearForms.dirac h]) μ⟩
theorem integ_add (h' : IsLetter l') : integ μ (l + l') = integ μ l + integ μ l' := 
  (LetterLinearForms.cont (h.add h')).eq ((LetterLinearForms.cont h).add (LetterLinearForms.cont h')) (by simp [LetterLinearForms.dirac h, LetterLinearForms.dirac h', LetterLinearForms.dirac (h.add h'), mul_add]) μ
theorem integ_smul (c : Λ) : integ μ (c • l) = c * integ μ l := 
  (LetterLinearForms.cont (h.smul c)).eq ((LetterLinearForms.cont h).mul c) (by simp [LetterLinearForms.dirac h, LetterLinearForms.dirac (h.smul c), mul_left_comm]) μ
theorem integ_map (f : Λ →+* Λ') [IsLocalHom f] : integ (mapCoeff G f μ) (f ∘ l) = f (integ μ l) := 
  ((LetterLinearForms.cont (h.map f)).coeff f).eq ((LetterLinearForms.cont h).map f) (by simp [LetterLinearForms.dirac h, LetterLinearForms.dirac (h.map f)]) μ
theorem integ_push [IsFiniteZpModule p G'] (φ : G' →ₜ* G) (μ : Iwasawa Λ G') : integ (push Λ φ μ) l = integ μ (l ∘ φ) := 
  ((LetterLinearForms.cont h).pushed φ).eq (LetterLinearForms.cont (h.comp φ)) (by simp [LetterLinearForms.dirac h, LetterLinearForms.dirac (h.comp φ)]) μ
theorem integ_mem {𝔟 : Ideal Λ} (m : ∀ g, l g ∈ 𝔟) : integ μ l ∈ 𝔟 := LetterLinearForms.mem_of_near fun n => by
  obtain ⟨U, H⟩ := LetterLinearForms.riemann h n
  refine ⟨_, ?_, H μ⟩
  exact 𝔟.sum_mem fun g _ => 𝔟.mul_mem_left _ (m _)
theorem integ_congr_mod (h' : IsLetter l') {𝔟 : Ideal Λ} (m : ∀ g, l g - l' g ∈ 𝔟) : integ μ l - integ μ l' ∈ 𝔟 := by
  rw [← sub_add_cancel l l', (LetterLinearForms.sub h h').integ_add μ h', add_sub_cancel_right]
  exact (LetterLinearForms.sub h h').integ_mem μ m
theorem conv_isLetter : IsLetter (conv μ l) := fun n => (h n).imp fun _ H g u m =>
  (LetterLinearForms.left h _).integ_congr_mod μ (LetterLinearForms.left h _) fun a => by simpa only [mul_right_comm g a] using H (g * a) u m
theorem integ_conv : integ ν (conv μ l) = integ (μ * ν) l := by
  refine (LetterLinearForms.cont (h.conv_isLetter μ)).eq ((LetterLinearForms.cont h).shift μ) (fun a g => ?_) ν
  rw [LetterLinearForms.dirac (h.conv_isLetter μ), mul_comm μ]
  refine ((LetterLinearForms.cont (LetterLinearForms.left h g)).mul a).eq ((LetterLinearForms.cont h).shift _) (fun b k => ?_) μ
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, LetterLinearForms.dirac h, LetterLinearForms.dirac (LetterLinearForms.left h g), mul_assoc]
theorem conv_one : conv 1 l = l := funext fun g => by simpa [conv] using (LetterLinearForms.left h g).integ_of 1
theorem conv_mul : conv (μ * ν) l = conv μ (conv ν l) := funext fun g => by
  rw [conv, mul_comm, ← (LetterLinearForms.left h g).integ_conv]; unfold conv; simp only [mul_assoc]
protected theorem conv : IsLetter (conv μ l) := h.conv_isLetter μ

theorem exists_sum {ι : Type} [Fintype ι] (a : ι → Λ) (m : ∀ g, l g ∈ Ideal.span (Set.range a)) :
    ∃ k : ι → G → Λ, (∀ i, IsLetter (k i)) ∧ l = ∑ i, a i • k i := by
  obtain ⟨c, hc⟩ := (maximalIdeal Λ).exists_pow_inf_eq_pow_smul (Ideal.span (Set.range a))
  obtain ⟨k, k1, k2⟩ := LetterLinearForms.limit (fun n (k : ι → G → Λ) => ∀ g, (l - ∑ i, a i • k i) g ∈ maximalIdeal Λ ^ n • Ideal.span (Set.range a))
    (by simpa using m) fun n k hk Q => by
      obtain ⟨U, H⟩ := LetterLinearForms.exists_openSubgroup_sub_mem_pow (LetterLinearForms.sub h (LetterLinearForms.sum .univ fun i => (hk i).smul (a i))) (n + 1 + c)
      choose d d1 d2 using fun g => (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 (Q g)
      refine ⟨k + fun i (g : G) => d (g : G ⧸ U.toSubgroup).out i, ⟨fun i => (hk i).add (LetterLinearForms.step (U := U) fun g => d g.out i), fun g => ?_⟩, by simp [d1]⟩
      have := (hc (n + 1 + c) (by omega)).le (Submodule.mem_inf.2
        ⟨by simpa only [smul_eq_mul, Ideal.mul_top] using H g, Submodule.smul_le_right (sub_mem (Q g) (Q (g : G ⧸ U.toSubgroup).out))⟩)
      rw [Nat.add_sub_cancel, ← d2 (g : G ⧸ U.toSubgroup).out] at this
      convert Submodule.smul_mono le_rfl inf_le_right this using 1
      simp [Finsupp.sum_fintype, Finset.sum_add_distrib, mul_comm, sub_sub]
  refine ⟨k, k1, funext fun g => eq_of_forall_mk_eq (maximalIdeal Λ) fun n => ?_⟩
  obtain ⟨k', ⟨-, Q⟩, e⟩ := k2 n
  simp only [← Ideal.Quotient.eq] at e
  have : l g - (∑ i, a i • k' i) g ∈ maximalIdeal Λ ^ n := (Ideal.mul_le_inf (Q g)).1
  simpa [e] using Ideal.Quotient.eq.2 this

omit h in
theorem _root_.ArtinAllFields.CyclicPatchedModules.LetterLinearForms.conv_sum {ι : Type} (s : Finset ι) (a : ι → Λ) {k : ι → G → Λ} (h : ∀ i, IsLetter (k i)) (g) :
    conv μ (∑ i ∈ s, a i • k i) g = ∑ i ∈ s, a i * conv μ (k i) g := by
  induction s using Finset.cons_induction with
  | empty => exact (isLetter_const 0).integ_mem μ (𝔟 := ⊥) fun _ => rfl
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact ((LetterLinearForms.left ((h i).smul (a i)) g).integ_add μ (LetterLinearForms.left (LetterLinearForms.sum s fun i => (h i).smul (a i)) g)).trans
      (congrArg (· + _) ((LetterLinearForms.left (h i) g).integ_smul μ (a i)))

theorem exists_conv_residue (reg : mapCoeff G (residue Λ) μ ∈ nonZeroDivisors _) : ∃ k, IsLetter k ∧ ∀ g, l g - conv μ k g ∈ maximalIdeal Λ := by
  have eq : ∀ x y, x - y ∈ maximalIdeal Λ ↔ residue Λ x = residue Λ y := fun x y => Ideal.Quotient.eq.symm
  choose s hs using residue_surjective (R := Λ)
  have : (fun g => residue Λ (l g)) ∈ Submodule.span (ResidueField Λ)
      (Set.range fun (k : {k : G → Λ // IsLetter k}) g => residue Λ (conv μ k.1 g)) := by
    by_contra n
    obtain ⟨φ, ne, le⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨U, H⟩ := LetterLinearForms.exists_openSubgroup_sub_mem_pow h 1
    simp only [pow_one, eq] at H
    refine ne ((congrArg φ (funext H)).trans (LetterLinearForms.dual_eq_zero (U := U) reg φ (fun V c => ?_) fun g => residue Λ (l g.out)))
    refine .trans (congrArg φ (funext fun g => ?_)) (le (Submodule.subset_span ⟨⟨_, LetterLinearForms.step fun g => s (c g)⟩, rfl⟩))
    have := LetterLinearForms.spec (LetterLinearForms.left (LetterLinearForms.step fun g => s (c g)) g) μ 1 V (fun h => s (c (g * h))) (by simp)
    rw [pow_one, eq] at this
    refine .trans ?_ this.symm
    rw [proj_mapCoeff]
    induction proj V μ using Level.induction with
    | single g a => simp [hs]
    | add x y a b => simp only [map_add, a, b]
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  refine ⟨∑ k ∈ c.support, s (c k) • k.1, LetterLinearForms.sum _ fun k => k.2.smul _, fun g => ?_⟩
  rw [eq, LetterLinearForms.conv_sum μ _ _ Subtype.property, ← congrFun e g]
  simp [Finsupp.sum, hs]

theorem exists_conv (reg : mapCoeff G (residue Λ) μ ∈ nonZeroDivisors _) : ∃ k, IsLetter k ∧ conv μ k = l := by
  obtain ⟨k, k1, k2⟩ := LetterLinearForms.limit (fun n (k : Unit → G → Λ) => ∀ g, l g - conv μ (k ()) g ∈ maximalIdeal Λ ^ n) (by simp) fun n k hk Q => by
    obtain ⟨r, a, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal Λ ^ n))
    have ha : ∀ i, a i ∈ maximalIdeal Λ ^ n := fun i => e.le (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨u, u1, u2⟩ := (LetterLinearForms.sub h ((hk ()).conv μ)).exists_sum a fun g => e.ge (Q g)
    choose d d1 d2 using fun i => (u1 i).exists_conv_residue μ reg
    have D := LetterLinearForms.sum .univ fun i => (d1 i).smul (a i)
    refine ⟨fun _ => k () + ∑ i, a i • d i, ⟨fun _ => (hk ()).add D, fun g => ?_⟩, fun () g => ?_⟩
    · have : conv μ (k () + ∑ i, a i • d i) g = conv μ (k ()) g + conv μ (∑ i, a i • d i) g := (LetterLinearForms.left (hk ()) g).integ_add μ (LetterLinearForms.left D g)
      rw [this, LetterLinearForms.conv_sum μ _ _ d1, ← sub_sub, ← Pi.sub_apply l, u2, Finset.sum_apply, ← Finset.sum_sub_distrib, pow_succ]
      exact sum_mem fun i _ => by simpa [mul_sub] using Ideal.mul_mem_mul (ha i) (d2 i g)
    · simpa using Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right (d i g) _ (ha i)
  refine ⟨k (), k1 (), funext fun g => eq_of_forall_mk_eq (maximalIdeal Λ) fun n => ?_⟩
  obtain ⟨k', ⟨hk, Q⟩, e⟩ := k2 n
  rw [Ideal.Quotient.eq.2 (Q g), eq_comm, Ideal.Quotient.eq]
  exact (LetterLinearForms.left (hk ()) g).integ_congr_mod μ (LetterLinearForms.left (k1 ()) g) fun _ => e _ _

theorem integ_taylor [Fact p.Prime] [PComplete p Λ'] (x : Pt Λ' G Λ) [IsLocalHom x] (μ : Iwasawa Λ' G) :
    integ (x.taylor μ) l = integ (mapCoeff G (x.comp (algebraMap Λ' _)) μ) fun g => x.chr g * l g := by
  have L : IsLetter fun g => x.chr g * l g := (LetterLinearForms.of_adicCont (LetterLinearForms.chr_cont x)).mul h
  refine LetterLinearForms.Cont.eq (F := fun μ => integ (x.taylor μ) l) ⟨fun a b => ?_, fun n => ?_⟩ ((LetterLinearForms.cont L).coeff _) (fun a g => ?_) μ
  · rw [map_add, (LetterLinearForms.cont h).1]
  · obtain ⟨U, H⟩ := LetterLinearForms.riemann h n
    obtain ⟨V, hV⟩ := LetterLinearForms.chr_cont x n
    refine ⟨U ⊓ V, fun ν e => (Submodule.sub_mem_iff_left _ ?_).1 (H _)⟩
    have : proj U (mapCoeff G (Ideal.Quotient.mk (maximalIdeal Λ ^ n)) (x.taylor ν)) = 0 :=
      (augIdeal_le (I := RingHom.ker ((proj U).toRingHom.comp ((mapCoeff G (Ideal.Quotient.mk (maximalIdeal Λ ^ n))).comp x.taylor)))).2
        (fun g m => by
          simp [Pt.taylor_of, Ideal.Quotient.eq.2 (hV g m.2), (QuotientGroup.eq_one_iff (N := U.toSubgroup) g).2 m.1, MonoidAlgebra.one_def])
        ((ker_proj (U ⊓ V)).le e)
    refine Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_proj_mapCoeff, this]; rfl
  · rw [map_mul, Pt.taylor_algebraMap, Pt.taylor_of, ← mul_assoc, ← map_mul, LetterLinearForms.dirac h]
    simp [LetterLinearForms.dirac L, mul_assoc]
end IsLetter

theorem integral_padicIntHom_comp [Fact p.Prime] [PComplete p Λ] {f : G → ℤ_[p]} (h : Continuous f) : integ μ (padicIntHom p Λ ∘ f) = measureIntegral μ f := 
  eq_of_forall_mk_eq (maximalIdeal Λ) fun n => by
    obtain ⟨U, H⟩ := LetterLinearForms.exists_openSubgroup_pow_dvd_sub h n
    obtain ⟨c, hc⟩ : ∃ c : G ⧸ U.toSubgroup → ℤ, ∀ g : G, (p : ℤ_[p]) ^ n ∣ f g - c g := ⟨fun g => (f g.out).appr n, fun g => by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
      simpa [e] using (Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (f (g * u)))).sub (H g u u.2)⟩
    rw [Ideal.Quotient.eq.2 (LetterLinearForms.mem_of_dvd (pow_dvd_moment_sub_sum μ h n U c hc)), Ideal.Quotient.eq]
    exact (isLetter_padicIntHom_comp h).integ_spec μ n U _ fun g => LetterLinearForms.mem_of_dvd (p := p) (by simpa using map_dvd (padicIntHom p Λ) (hc g))

theorem integ_chr [PComplete p Λ'] (x : Pt Λ' G Λ) [IsLocalHom x] (μ : Iwasawa Λ' G) :
    integ (mapCoeff G (x.comp (algebraMap Λ' _)) μ) (fun g => x.chr g) = x μ := 
  have L := LetterLinearForms.of_adicCont (LetterLinearForms.chr_cont x)
  ((LetterLinearForms.cont L).coeff _).eq (LetterLinearForms.cont_pt x) (fun a g => by rw [map_mul, mapCoeff_algebraMap, mapCoeff_of, LetterLinearForms.dirac L, map_mul]; rfl) μ

end ArtinAllFields.CyclicPatchedModules
