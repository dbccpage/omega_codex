import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Fibre
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')
open scoped PowerSeries Classical

theorem los {X : ℕ → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ x : ∀ i, X i, ∀ᶠ i in NatHyperfilter, P i (x i)) : ∀ᶠ i in NatHyperfilter, ∀ x, P i x :=
  (h fun i => Classical.epsilon fun x => ¬ P i x).mono fun i k x => by_contra fun n => Classical.epsilon_spec (p := fun x => ¬ P i x) ⟨x, n⟩ k

theorem ae_iff {P : Prop} {Q : ℕ → Prop} : (P ↔ ∀ᶠ m in NatHyperfilter, Q m) ↔ ∀ᶠ m in NatHyperfilter, (Q m ↔ P) := by
  by_cases h : P <;> simp only [h, true_iff, iff_true, false_iff, iff_false, Ultrafilter.eventually_not]

variable (S S') in
structure Test where
  Q : Type
  [grp : CommGroup Q]
  [top : TopologicalSpace Q]
  [disc : DiscreteTopology Q]
  [fin : Fintype Q]
  F : S.LevelClassGroup →ₜ* Q
  f : ∀ m, (S' m).LevelClassGroup →ₜ* Q
  lim : ∀ s, ofSeq p s ∈ K.G → ∀ᶠ m in NatHyperfilter, f m (cl _ _ (ofAbsGaloisRat p (s m))) = F (cl _ _ (ofSeq p s))

attribute [instance] Test.grp Test.top Test.disc Test.fin

def test (U : OpenSubgroup S.LevelClassGroup) : Test S S' where
  Q := S.LevelClassGroup ⧸ U.toSubgroup
  disc := QuotientGroup.discreteTopology U.isOpen
  fin := .ofFinite _
  F := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  f := (fseq hK st).quo U
  lim := (fseq hK st).quo_spec U

theorem test_ker (U : OpenSubgroup S.LevelClassGroup) (x) : x ∈ U ↔ (test hK st U).F x = 1 := (QuotientGroup.eq_one_iff (N := U.toSubgroup) x).symm

namespace Test
variable (τ : Test S S')

include hK in
theorem lim' (s : ℕ → GQ) : ∀ᶠ m in NatHyperfilter, τ.f m (cl _ _ (ofAbsGaloisRat p (s m))) = τ.F (cl _ _ (ofSeq p s)) := by
  by_cases h : ofSeq p s ∈ K.G
  · exact τ.lim s h
  · exact (ae_iff.1 (ofSeq_mem hK (s := s))).mono fun m e => by rw [cl, cl, dif_neg h, dif_neg (mt e.1 h), map_one, map_one]

theorem exists_seq (x) : ∃ s, τ.F (cl _ _ (ofSeq p s)) = τ.F x := by
  obtain ⟨g, rfl⟩ : ∃ g, toCl K.G S.set g = x := Quot.mk_surjective x
  obtain ⟨s, h⟩ := (FixedSeq.classField (K := K.K) (openKernel τ.F)).exists_ofSeq g
  obtain ⟨m, e : τ.F _ = 1⟩ := FixedSeq.mem_classField.1 h
  exact ⟨s, by rw [← mul_inv_cancel_left g.1 (ofSeq p s), cl_mul g.2 m, map_mul, e, mul_one, cl_coe]⟩

include hK in
theorem surj (h : Function.Surjective τ.F) : ∀ᶠ m in NatHyperfilter, Function.Surjective (τ.f m) := eventually_all.2 <| h.forall.2 fun x =>
  (τ.exists_seq x).elim fun s e => (τ.lim' hK s).mono fun _ k => ⟨_, k.trans e⟩

end Test

variable {R R' : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] {a' b' : ∀ m, 𝔸 R (S' m).LevelClassGroup} {a b : 𝔸 (UltraRing R) S.LevelClassGroup}

def Test.Ok (τ : Test S S') (a' : ∀ m, 𝔸 R (S' m).LevelClassGroup) (a : 𝔸 (UltraRing R) S.LevelClassGroup) : Prop := ∀ q, IsLaurentUltralimit (fun m => cf (τ.f m) (a' m) q) (cf τ.F a q)

theorem cf_test_eq_coeff_proj {A : Type} [CommRing A] (θ : Iwasawa A S.LevelClassGroup) (U q) : cf (test hK st U).F θ q = (proj U θ).coeff q :=
  QuotientGroup.induction_on q (fibreMeasure_eq_coeff_proj _ θ (test_ker hK st U))

theorem isLim_of (h : ∀ U, (test hK st U).Ok a' a) : IsLim a' a := fun U U' e s => by
  replace h := h U
  have k := test_ker hK st U
  generalize test hK st U = τ at h k
  have e' : ∀ᶠ m in NatHyperfilter, ∀ s, cl _ _ (ofAbsGaloisRat p s) ∈ U' m ↔ τ.f m (cl _ _ (ofAbsGaloisRat p s)) = 1 :=
    los fun s => ((ae_iff.1 (e s)).and (τ.lim' hK s)).mono fun m h => by rw [h.1, h.2, k]
  have := h (τ.F (cl _ _ (ofSeq p s)))
  rw [fibreMeasure_eq_coeff_proj _ _ k] at this
  refine this.congr (d := fun m => (proj (U' m) (a' m)).coeff (QuotientGroup.mk (cl _ _ (ofAbsGaloisRat p (s m))))) ((e'.and (τ.lim' hK s)).mono fun m h => ?_)
  rw [← h.2]
  refine fibreMeasure_eq_coeff_proj _ _ (fun x => ?_) _
  obtain ⟨g, rfl⟩ : ∃ g, toCl K.G (S' m).set g = x := Quot.mk_surjective x
  rw [← (fseq hK st).proPClassGroup_ofAbsGaloisRat (m := m) g]; exact h.1 _

include hK st

theorem isLim_iff : IsLim a' a ↔ ∀ τ : Test S S', τ.Ok a' a := by
  refine ⟨fun h τ q => ?_, fun h => isLim_of hK st fun _ => h _⟩
  by_cases! k : ∀ x, τ.F x ≠ q
  · have : ∀ᶠ m in NatHyperfilter, ∀ x, τ.f m x ≠ q := los fun c => ((fseq hK st).exists_clLim c).elim fun x l =>
      (FixedSeq.HomLim.apply (X := fseq hK st) (f := fun m => τ.f m) (F := τ.F) τ.lim l).mono fun _ e => e.trans_ne (k x)
    rw [fibreMeasure_eq_zero _ _ k]; exact IsLaurentUltralimit.zero.congr (this.mono fun _ k => (fibreMeasure_eq_zero _ _ k).symm)
  obtain ⟨x, rfl⟩ := k
  obtain ⟨s, e⟩ := τ.exists_seq x
  rw [← e, fibreMeasure_eq_coeff_proj _ _ (mem_openKernel _)]
  exact IsLaurentUltralimit.congr (c := fun m => (proj (openKernel (τ.f m)) (a' m)).coeff (QuotientGroup.mk (cl _ _ (ofAbsGaloisRat p (s m)))))
    (h (openKernel τ.F) (fun m => openKernel (τ.f m)) (fun s => ae_iff.2 ((τ.lim' hK s).mono fun _ e => e.congr_left)) s)
    ((τ.lim' hK s).mono fun m e => by rw [← e, fibreMeasure_eq_coeff_proj _ _ (mem_openKernel _)])

theorem lim_congr (h : IsLim a' a) (e : ∀ᶠ m in NatHyperfilter, a' m = b' m) : IsLim b' a :=
  (isLim_iff hK st).2 fun τ q => ((isLim_iff hK st).1 h τ q).congr (e.mono fun _ e => by rw [e])

theorem lim_unique (h : IsLim a' a) (k : IsLim b' b) (e : ∀ᶠ m in NatHyperfilter, a' m = b' m) : a = b := Iwasawa.ext fun U => by
  ext q : 2
  exact (cf_test_eq_coeff_proj hK st a U q).symm.trans
    ((((isLim_iff hK st).1 (lim_congr hK st h e) _ _).unique ((isLim_iff hK st).1 k _ _)).trans (cf_test_eq_coeff_proj hK st b U q))

theorem lim_add (h : IsLim a' a) (k : IsLim b' b) : IsLim (fun m => a' m + b' m) (a + b) := by
  rw [isLim_iff hK st] at *
  exact fun τ q => by simpa only [fibreMeasure_add] using (h τ q).add (k τ q)

theorem lim_mul (h : IsLim a' a) (k : IsLim b' b) : IsLim (fun m => a' m * b' m) (a * b) := by
  rw [isLim_iff hK st] at *
  exact fun τ q => by simp only [fibreMeasure_mul]; exact .sum _ fun _ => (h τ _).mul (k τ _)

theorem lim_map (h : IsLim a' a) (f : R →+* R') [IsLocalHom f] : IsLim (fun m => measureRingMap f (a' m)) (measureRingMap (UltraRing.map f) a) := by
  rw [isLim_iff hK st] at *
  exact fun τ q => by simpa only [measureRingMap, fibreMeasure_mapCoeff] using (h τ q).map f

theorem lim_part (h : IsLim a' a) (σ : Test S S') (c) : IsLim (fun m => part {x | σ.f m x = c} (a' m)) (part {x | σ.F x = c} a) := by
  rw [isLim_iff hK st] at *
  intro τ q
  simp only [cf_part_eq_cf_prod (p := p)]
  exact h ⟨_, σ.F.prod τ.F, fun m => (σ.f m).prod (τ.f m), fun s m => ((σ.lim s m).and (τ.lim s m)).mono fun _ e => Prod.ext e.1 e.2⟩ (c, q)

theorem lim_push {F : Fld E} {T : F.Lev} {T'} (hF : IsFixedField F.G) (tt : Stages T T') (h : IsLim a' a) (Φ : S.LevelClassGroup →ₜ* T.LevelClassGroup)
    (φ : ∀ m, (S' m).LevelClassGroup →ₜ* (T' m).LevelClassGroup) (e : ∀ g ∈ K.G, Φ (cl _ _ g) = cl _ _ g) (e' : ∀ᶠ m in NatHyperfilter, ∀ g ∈ K.G, φ m (cl _ _ g) = cl _ _ g) :
    IsLim (fun m => push _ (φ m) (a' m)) (push _ Φ a) := (isLim_iff hF tt).2 fun τ q => by
  simp only [cf_push_eq_cf_comp]
  refine (isLim_iff hK st).1 h ⟨_, τ.F.comp Φ, fun m => (τ.f m).comp (φ m), fun s k => ?_⟩ q
  filter_upwards [e', (ofSeq_mem hK).1 k, τ.lim' hF s] with m a b c
  rwa [← a _ b, ← e _ k] at c

theorem exists_lim [PComplete p R] {N} (h : ∀ᶠ m in NatHyperfilter, HasPole N (a' m)) : ∃ a : 𝔸 _ S.LevelClassGroup, IsLim a' a := by
  have ch : ringChar (ResidueField R) = p := CharP.ringChar_of_prime_eq_zero Fact.out
    (by rw [← map_natCast (residue R), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p R)
  have po (U q) : Poles fun m => cf ((test hK st U).f m) (a' m) q := fun e => by
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
    replace hn (q : (test hK st U).Q) : q ^ p ^ n = 1 := QuotientGroup.induction_on q fun x => (QuotientGroup.eq_one_iff _).2 (hn x)
    refine ⟨-N (n + e), h.mono fun m h k l => ?_⟩
    by_cases! z : ∀ x, (test hK st U).f m x ≠ q
    · simp [fibreMeasure_eq_zero _ _ z, (𝕆.isLinear_coeff k).map_zero]
    obtain ⟨x, rfl⟩ := z
    simp only [fibreMeasure_eq_coeff_proj _ _ (mem_openKernel _)]
    exact Ideal.pow_le_pow_right le_add_self (h (n + e) (openKernel ((test hK st U).f m))
      (fun g => by rw [mem_openKernel, ch, map_pow, pow_add, pow_mul, hn, one_pow]) x k (by omega))
  choose y hy using fun U q => (po U q).exists
  refine ⟨Iwasawa.mk (fun U => .ofCoeff (Finsupp.equivFunOnFinite.symm (y U))) fun U V l => ?_, isLim_of hK st fun U q => by rw [cf_test_eq_coeff_proj]; exact hy U q⟩
  have k (σ τ : Test S S') (ψ : σ.Q →* τ.Q) (e : ∀ᶠ m in NatHyperfilter, ∀ x, ψ (σ.f m x) = τ.f m x) (y : σ.Q → _) (z q)
      (hy : ∀ q, IsLaurentUltralimit (fun m => cf (σ.f m) (a' m) q) (y q)) (hz : IsLaurentUltralimit (fun m => cf (τ.f m) (a' m) q) z) :
      Finsupp.mapDomain ψ (Finsupp.equivFunOnFinite.symm y) q = z := by
    rw [(hz.congr (e.mono fun m e => fibreMeasure_comp_eq_sum (σ.f m) _ _ ψ e q)).unique (.sum _ hy)]
    simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter]
  ext q : 2
  exact k (test hK st U) (test hK st V) (QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) l)
    ((((fseq hK st).quo_spec U).comp (QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) l)).unique ((fseq hK st).quo_spec V)) _ _ q (hy U) (hy V q)

theorem cf_test_meas_eq_mk {R : Type} [CommRing R] [IsLocalRing R] (θ : ∀ m, Iwasawa R (S' m).LevelClassGroup) (U q) :
    cf (test hK st U).F (meas hK st θ) q = UltraRing.mk fun m => cf ((test hK st U).f m) (θ m) q :=
  (cf_test_eq_coeff_proj hK st _ U q).trans (UltraRing.coeff_mkGroupRing _ _)

def iwasawaUltralimitHom : (∀ m, 𝕀 R (S' m).LevelClassGroup) →+* 𝕀 (UltraRing R) S.LevelClassGroup := (mapCoeff _ ser).comp (meas hK st)

theorem lim_inc (u : ∀ m, 𝕀 R (S' m).LevelClassGroup) : IsLim (fun m => inc R _ (u m)) (inc _ _ (iwasawaUltralimitHom hK st u)) := isLim_of hK st fun U q => by
  simp only [inc, iwasawaUltralimitHom, RingHom.comp_apply, fibreMeasure_mapCoeff, cf_test_meas_eq_mk]; exact .of _

theorem meas_congr {R : Type} [CommRing R] [IsLocalRing R] (a b : ∀ m, Iwasawa R (S' m).LevelClassGroup) (e : ∀ᶠ m in NatHyperfilter, a m = b m) : meas hK st a = meas hK st b := Iwasawa.ext fun U => by
  have k (q) : cf (test hK st U).F (meas hK st a) q = cf (test hK st U).F (meas hK st b) q := by
    rw [cf_test_meas_eq_mk, cf_test_meas_eq_mk]; exact UltraRing.mk_congr (e.mono fun _ e => by rw [e])
  simp only [cf_test_eq_coeff_proj] at k
  ext q : 2; exact k q

theorem isUnit_iwasawaUltralimitHom_iff [PComplete p R] (u : ∀ m, 𝕀 R (S' m).LevelClassGroup) : IsUnit (iwasawaUltralimitHom hK st u) ↔ ∀ᶠ m in NatHyperfilter, IsUnit (u m) := by
  have o (q : (test hK st ⊤).Q) : q = 1 := QuotientGroup.subsingleton_quotient_top.elim _ _
  have := cf_test_meas_eq_mk hK st u ⊤ 1
  simp only [cf_one_eq_aug_of_trivial _ _ fun _ => o _] at this
  simp only [Iwasawa.isUnit_iff, iwasawaUltralimitHom, RingHom.comp_apply, aug_mapCoeff, this, PowerSeries.isUnit_iff_constantCoeff,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ser, UltraRing.isUnit_mk]

theorem lim_int (n : ℤ) : IsLim (R := R) (S := S) (S' := S') (fun _ => n) n := by simpa using lim_inc (R := R) hK st n

section
variable {ι : Type} (s : Finset ι) {a' : ι → ∀ m, 𝔸 R (S' m).LevelClassGroup} {a : ι → 𝔸 (UltraRing R) S.LevelClassGroup}

theorem lim_sum (h : ∀ i ∈ s, IsLim (a' i) (a i)) : IsLim (fun m => ∑ i ∈ s, a' i m) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using lim_int hK st 0
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using lim_add hK st h.1 (ih h.2)

theorem lim_prod (h : ∀ i, IsLim (a' i) (a i)) : IsLim (fun m => ∏ i ∈ s, a' i m) (∏ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using lim_int hK st 1
  | cons i s _ ih => simpa only [Finset.prod_cons] using lim_mul hK st (h i) ih
end

theorem lim_pow (h : IsLim a' a) (n : ℕ) : IsLim (fun m => a' m ^ n) (a ^ n) := by simpa using lim_prod hK st (.range n) fun _ => h

theorem isLim_measureNorm_openKernel (h : IsLim a' a) (τ : Test S S') (su : Function.Surjective τ.F) : IsLim (fun m => nm (openKernel (τ.f m)) (a' m)) (nm (openKernel τ.F) a) := by
  refine lim_congr hK st ?_ ((τ.surj hK su).mono fun m k => (measureNorm_openKernel_eq_det (τ.f m) (a' m) k).symm)
  simp only [measureNorm_openKernel_eq_det _ _ su, Matrix.det_apply', Matrix.of_apply]
  exact lim_sum hK st _ fun _ _ => lim_mul hK st (lim_int hK st _) (lim_prod hK st _ fun _ => lim_part hK st h τ _)

theorem lim_star (h : IsLim a' a) (k : IsLim b' b) (τ : Test S S') (su : Function.Surjective τ.F)
    (H : ∀ᶠ m in NatHyperfilter, MC.Star ⊥ (openKernel (τ.f m)) (a' m) (b' m)) : MC.Star ⊥ (openKernel τ.F) a b := by
  simp only [MC.Star, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at H ⊢
  obtain ⟨u, H⟩ := Filter.skolem.1 H
  refine ⟨_, lim_unique hK st (lim_mul hK st (isLim_measureNorm_openKernel hK st h τ su) (lim_pow hK st k _))
    (lim_mul hK st (lim_mul hK st (lim_inc hK st u) (lim_pow hK st h _)) (isLim_measureNorm_openKernel hK st k τ su)) ?_⟩
  filter_upwards [H, τ.surj hK su] with m e s
  rwa [index_openKernel _ su, ← index_openKernel _ s]

end ArtinAllFields.EF.MC.DeterminantLimit
