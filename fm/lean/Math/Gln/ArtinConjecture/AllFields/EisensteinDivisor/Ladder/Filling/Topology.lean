import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
namespace ArtinAllFields.EisensteinLadder.FlagFilling.ScalarSelmerTopology
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [hp' : Fact p.Prime] {O Γ A B R T : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommRing A] [CommRing B] [CommRing R] [TopologicalSpace T]

def agree (x y : B →+* R) (I : Ideal R) : Subring B := ((Ideal.Quotient.mk I).comp x).eqLocus ((Ideal.Quotient.mk I).comp y)

theorem mem_agree {x y : B →+* R} {I μ} : μ ∈ agree x y I ↔ x μ - y μ ∈ I := Ideal.Quotient.eq

section
variable {x y : Pt O Γ R} {J : Ideal R} (hp : (p : R) ∈ J) (h : ∀ μ, x μ - y μ ∈ J)
include hp h

omit hp' [IsCoef p O] [IsFiniteZpModule p Γ] in
theorem pow_mem_agree (j : ℕ) (μ) : μ ^ p ^ j ∈ agree x y (J ^ (j + 1)) := by
  rw [mem_agree, map_pow, map_pow]
  exact SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 (h μ)) j)

theorem mem_of_agree (j : ℕ) (D : Subring (Iwasawa O Γ)) (hC : agree x y (J ^ (j + 1)) ≤ D) (hG : ∀ g, of O g ∈ D) (μ) : μ ∈ D := by
  induction j generalizing D μ with
  | zero => exact hC (mem_agree.2 (by simpa using h μ))
  | succ j ih =>
    have all := ih (Subring.closure (agree x y (J ^ (j + 1)) ∪ Set.range fun g : Γ => of O g))
      (fun _ a => Subring.subset_closure (.inl a)) fun g => Subring.subset_closure (.inr ⟨g, rfl⟩)
    have p1 (c) (hc : c ∈ agree x y (J ^ (j + 1))) : p * c ∈ D := hC <| mem_agree.2 <| by
      rw [map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul hp (mem_agree.1 hc)
    have p2 (μ) : ∀ c ∈ agree x y (J ^ (j + 1)), p * c * μ ∈ D := by
      refine Subring.InClosure.recOn (C := fun μ => ∀ c ∈ agree x y (J ^ (j + 1)), p * c * μ ∈ D) (all μ)
        (fun c hc => D.mul_mem (p1 c hc) D.one_mem) (fun c hc => D.mul_mem (p1 c hc) (D.neg_mem D.one_mem)) ?_
        fun ha hb c hc => by rw [mul_add]; exact D.add_mem (ha c hc) (hb c hc)
      rintro z (hz | ⟨g, rfl⟩) a ha c hc
      · simpa only [mul_assoc] using ha _ (Subring.mul_mem _ hc hz)
      · rw [mul_left_comm]; exact D.mul_mem (hG g) (ha c hc)
    have p3 (μ : Iwasawa O Γ) : p * μ ∈ D := by simpa only [mul_one] using p2 μ 1 (Subring.one_mem _)
    refine PointAux.mem_subring D hG p3 (fun ν => ?_) μ
    induction all ν using Subring.closure_induction with
    | mem z hz =>
      obtain hz | ⟨g, rfl⟩ := hz
      · refine hC (mem_agree.2 ?_)
        rw [map_pow, map_pow]
        exact SModEq.sub_mem.1 (SModEq.pow_add_one hp j.succ_ne_zero (SModEq.sub_mem.2 (mem_agree.1 hz)))
      · exact D.pow_mem (hG g) _
    | zero => exact D.pow_mem D.zero_mem _
    | one => exact D.pow_mem D.one_mem _
    | add a b _ _ ha hb =>
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp'.out a b
      simp only [e, mul_assoc]; exact D.add_mem (D.add_mem ha hb) (p3 _)
    | neg a _ ha => rw [neg_pow]; exact D.mul_mem (D.pow_mem (D.neg_mem D.one_mem) _) ha
    | mul a b _ _ ha hb => rw [mul_pow]; exact D.mul_mem ha hb

theorem finite_agree (j : ℕ) : Module.Finite (agree x y (J ^ (j + 1))) (Iwasawa O Γ) := by
  have pw := pow_mem_agree hp h j
  have gen := mem_of_agree hp h j
  generalize agree x y (J ^ (j + 1)) = C at pw gen ⊢
  let U := (powMonoidHom (p ^ j) : Γ →* Γ).range
  have := U.quotient_finite_of_isOpen (IsFiniteZpModule.isOpen_range_pow Γ j)
  let D := Algebra.adjoin C (Set.range fun q : Γ ⧸ U => of O q.out)
  have hC : C ≤ D.toSubring := fun c hc => D.algebraMap_mem ⟨c, hc⟩
  have : Algebra.FiniteType C (Iwasawa O Γ) := ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, (eq_top_iff (a := D)).2 fun μ _ =>
    gen D.toSubring hC (fun g => by
      obtain ⟨a, e⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ U))
      rw [← eq_inv_mul_iff_mul_eq.1 e, map_mul, powMonoidHom_apply, map_pow]
      exact D.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (hC (pw _))) μ⟩⟩
  have : Algebra.IsIntegral C (Iwasawa O Γ) :=
    ⟨fun μ => .of_pow (pow_pos hp'.out.pos j) (isIntegral_algebraMap (x := (⟨_, pw μ⟩ : C)))⟩
  exact Algebra.IsIntegral.finite
end

theorem isCont_transfer [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A R] [Algebra B R] (y : B →+* A) [IsLocalHom y]
    (C : Subring B) (fin : Module.Finite C B) (e : ∀ c ∈ C, algebraMap B R c = algebraMap A R (y c)) {q : ℕ} (hq : 0 < q)
    (pw : ∀ μ, μ ^ q ∈ C) {f : T → R} (h : IsCont B f) : IsCont A f := by
  obtain ⟨N, fg, mem, ev⟩ := h
  obtain ⟨s, hs⟩ := fg.restrictScalars (R := C)
  have sm (c) (hc : c ∈ C) (r : R) : c • r = y c • r := by rw [Algebra.smul_def, Algebra.smul_def, e c hc]
  have le (r) (hr : r ∈ N) : r ∈ Submodule.span A (s : Set R) :=
    Submodule.span_induction (fun _ a => Submodule.subset_span a) (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun (c : C) r _ a => show c.1 • r ∈ _ from (sm c c.2 r).symm ▸ Submodule.smul_mem _ _ a) (hs.ge hr)
  let I : Ideal B := Ideal.span (maximalIdeal B ∩ C)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B) (J := I)
    (fun μ a => ⟨q, Ideal.subset_span ⟨Ideal.pow_mem_of_mem _ a _ hq, pw μ⟩⟩) (IsNoetherian.noetherian _)
  have key (n : ℕ) : ∀ r ∈ I ^ n • N, r ∈ maximalIdeal A ^ n • Submodule.span A (s : Set R) := by
    induction n with
    | zero => simpa using le
    | succ n ih =>
      rw [pow_succ', pow_succ', Submodule.mul_smul, Submodule.mul_smul]
      refine fun r hr => Submodule.smul_induction_on hr (fun a ha => ?_) fun _ _ => add_mem
      induction ha using Submodule.span_induction with
      | mem c hc => intro r hr; rw [sm c hc.2]; exact Submodule.smul_mem_smul (map_nonunit y c hc.1) (ih r hr)
      | zero => simp
      | add a b _ _ ha hb => intro r hr; rw [add_smul]; exact add_mem (ha r hr) (hb r hr)
      | smul b a _ ha => intro r hr; rw [smul_eq_mul, mul_comm, mul_smul]; exact ha _ (Submodule.smul_mem _ _ hr)
  refine ⟨_, ⟨s, rfl⟩, fun t => le _ (mem t), fun n t => (ev (k * n) t).mono fun t' a => ?_⟩
  rw [ringJacobson_eq_maximalIdeal] at a ⊢
  exact key n _ (Submodule.smul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono hk n) a)

theorem isCont_of_sub [IsLocalRing R] [IsArtinianRing R] [IsLocalRing A] (iA : Algebra A R) (hp : (p : R) ∈ maximalIdeal R) (x : Pt O Γ R)
    (x₀ : Pt O Γ A) [IsLocalHom x₀] (h : ∀ μ, x μ - algebraMap A R (x₀ μ) ∈ maximalIdeal R) (f : T → R)
    (hf : letI := x.toAlgebra; IsCont (Iwasawa O Γ) f) : IsCont A f := by
  obtain ⟨j, hj⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have fin := finite_agree (y := (algebraMap A R).comp x₀) hp h j
  let _ := x.toAlgebra
  refine isCont_transfer x₀ _ fin (fun c hc => ?_) (pow_pos hp'.out.pos j) (pow_mem_agree hp h j) hf
  have := mem_agree.1 hc
  rw [pow_succ, hj, zero_mul] at this
  exact sub_eq_zero.1 this

variable {K : LimitField p} {S : Set (Place p)} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι R}

omit hp' in
theorem cocycles_le (iB : Algebra B R) (iA : Algebra A R) (H : ∀ f : K.toSubgroup → R, IsCont B f → IsCont A f) :
    ρ.cocycles B S ≤ ρ.cocycles A S := fun _ h => ⟨h.mul, .pi fun i => H _ (h.cont.apply i), h.unr⟩

theorem cocycles_of_hom [CA.IsCNL A] [CA.IsCNL B] (iB : Algebra B R) (iA : Algebra A R) (j : B →+* A) [hj : IsLocalHom j]
    (e : ∀ b, algebraMap B R b = algebraMap A R (j b)) (hS : IsPrimeSet K S) (hρ : ρ.IsRep B S) :
    ρ.IsRep A S ∧ ρ.cocycles A S = ρ.cocycles B S := by
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap B A) := hj
  have : IsScalarTower B A R := .of_algebraMap_eq e
  exact ⟨hρ.extend A, hρ.cocycles_extend A hS⟩

theorem cocycles_of_sub [IsLocalRing R] [IsArtinianRing R] [CA.IsCNL A] [CA.IsCNL B] [iA : Algebra A R] [iB : Algebra B R]
    (hp : (p : R) ∈ maximalIdeal R) (x : Pt O Γ R) (x₀ : Pt O Γ A) [IsLocalHom x₀] (h : ∀ μ, x μ - algebraMap A R (x₀ μ) ∈ maximalIdeal R)
    (j : B →+* Iwasawa O Γ) (hj : IsLocalHom j) (e : ∀ b, algebraMap B R b = x (j b)) (hS : IsPrimeSet K S) (hρ : ρ.IsRep B S) :
    ρ.IsRep A S ∧ ρ.cocycles A S = ρ.cocycles B S := by
  have : CA.IsCNL (Iwasawa O Γ) := {}
  let y := (algebraMap A R).comp x₀
  have xy := isCont_of_sub (T := K.toSubgroup) y.toAlgebra hp x (.id _) h
  have yx := isCont_of_sub (T := K.toSubgroup) x.toAlgebra hp y (.id _) fun μ => sub_mem_comm_iff.1 (h μ)
  obtain ⟨r, e1⟩ := cocycles_of_hom iB x.toAlgebra j e hS hρ
  obtain ⟨r1, r2, r3⟩ := r
  obtain ⟨r', e2⟩ := cocycles_of_hom (ρ := ρ) y.toAlgebra iA x₀ (fun _ => rfl) hS
    (letI := y.toAlgebra; ⟨r1, fun a b => xy _ (r2 a b), r3⟩)
  exact ⟨r', e2.trans (((cocycles_le y.toAlgebra x.toAlgebra yx).antisymm (cocycles_le x.toAlgebra y.toAlgebra xy)).trans e1)⟩

end ArtinAllFields.EisensteinLadder.FlagFilling.ScalarSelmerTopology
