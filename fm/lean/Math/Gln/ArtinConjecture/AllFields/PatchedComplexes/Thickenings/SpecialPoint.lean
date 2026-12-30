import Gln.ArtinConjecture.AllFields.PatchedComplexes.Thickenings.FreeIdeal
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.TorusStalk
namespace ArtinAllFields.CyclicPatchedModules.Thickenings
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R B : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B]
  {Pa : Patched E O} {Th : Theory E O}
open ArtinAllFields.CyclicPatchedModules.OneModule₂ (mem_eq self_mem)

theorem moments [PComplete p B] {K : Ideal B} {μ ν : Iwasawa B S.LevelClassGroup} (m : μ - ν ∈ K.map (algebraMap B _) ⊔ tors B S.LevelClassGroup) (hU : S.HasSplitArtinAndInjectiveUnits) {a} (ha : a ∈ S.U₀) :
    aug B _ μ - aug B _ ν ∈ K ∧ S.int μ F.dε - S.int ν F.dε ∈ K ∧ S.der μ (S.kummerClass a) - S.der ν (S.kummerClass a) ∈ K ⊔ Ideal.span {(p : B)} := by
  have hk : S.kummerClass a ∈ S.homs (ZMod p) := (BaseChange₃.isKummer_kummerClass_of_hypU hU ha.1).1
  have c := (isFn_dε (S := S)).continuous
  have c' := (isFn_val hk).continuous
  let l : Iwasawa B S.LevelClassGroup →ₗ[B] B := ⟨⟨(S.int · F.dε), fun μ ν => moment_add_left μ ν c⟩, fun r μ => moment_smul_left μ c r⟩
  let d : Iwasawa B S.LevelClassGroup →ₗ[B] B := ⟨⟨(S.der · (S.kummerClass a)), fun μ ν => moment_add_left μ ν c'⟩, fun r μ => moment_smul_left μ c' r⟩
  have z (t) (h : IsOfFinOrder t) : l (of B t) = 0 ∧ d (of B t) = 0 := by
    rw [← S.toCl_out t] at h
    have : F.dε (S.out t) = 0 := by
      obtain ⟨c, hc, -, -, z, -⟩ := F.exists_cyc
      obtain ⟨f, e⟩ := S.mem_homs_iff.1 (hc S)
      obtain ⟨m, -, q⟩ := F.q_spec
      simpa [(z (S.out t)).1 (by rw [e, (f.isOfFinOrder h).eq_one']; rfl), q, (Fact.out : p.Prime).ne_zero] using F.ε_eq (S.out t)
    exact ⟨(measureIntegral_of c t).trans (by simp [this]), (measureIntegral_of c' t).trans (by simp [ha.2 _ h])⟩
  let J : Ideal (Iwasawa B S.LevelClassGroup) :=
    { __ := K.toAddSubmonoid.comap (aug B S.LevelClassGroup) ⊓ (K.toAddSubmonoid.comap l ⊓ (K ⊔ Ideal.span {(p : B)}).toAddSubmonoid.comap d)
      smul_mem' r x := fun ⟨(u : aug B _ x ∈ K), (v : l x ∈ K), (w : d x ∈ K ⊔ _)⟩ =>
        show aug B _ (r * x) ∈ K ∧ S.int (r * x) F.dε ∈ K ∧ S.der (r * x) (S.kummerClass a) ∈ K ⊔ Ideal.span {(p : B)} by
        rw [map_mul, int_dε_mul]
        exact ⟨K.mul_mem_left _ u, add_mem (K.mul_mem_left _ u) (K.mul_mem_left _ v),
          (Submodule.sub_mem_iff_left _ (add_mem (Ideal.mem_sup_left (K.mul_mem_left _ u)) (Ideal.mul_mem_left _ _ w))).1
            (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (der_mul r x hk)))⟩ }
  have mem (x) : x ∈ J ↔ aug B _ x ∈ K ∧ l x ∈ K ∧ d x ∈ K ⊔ Ideal.span {(p : B)} := .rfl
  have le : K.map (algebraMap B _) ⊔ tors B S.LevelClassGroup ≤ J := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun r m => ?_) (augIdeal_le.2 fun t h => ?_)
    · rw [Ideal.mem_comap, mem, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul]
      exact ⟨K.mul_mem_right _ m, K.mul_mem_right _ m, Ideal.mem_sup_left (K.mul_mem_right _ m)⟩
    have o := z 1 .one
    rw [map_one] at o
    simp [mem, z t h, o]
  have := le m
  rwa [mem, map_sub, map_sub, map_sub] at this

variable {j : Fin (n + 1)} (σ : Spot Th S j)

def plus : Ideal σ.B := RingHom.ker σ.π ⊔ Ideal.span {aug _ _ (specialPointMeasure σ)} ⊔ Ideal.span {F.q * S.int (specialPointMeasure σ) F.dε}

theorem plus_eq : σ.eis.plus.comap σ.π = plus σ := by
  rw [plus, ← LocalRingTheory.sup_span_insert, sup_comm, ← Ideal.comap_map_of_surjective' _ σ.onto, Ideal.map_span, Set.image_pair, map_mul, map_natCast,
    Eis.plus, σ.L_eq, σ.L'_eq, σ.q_eq]

theorem low_le : Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ ≤ RingHom.ker σ.π ∧ σ.I ≤ RingHom.ker σ.π :=
  let ⟨a, b, c, _⟩ := Sh.low_le.1 σ.ker.ge; ⟨sup_le a b, c _ le_rfl⟩

variable {σ}

theorem plus_le {𝔤} (h : σ.eis.J ≤ 𝔤) : plus σ ⊔ Ideal.span {(p : σ.B)} ≤ 𝔤.comap σ.π := by
  simp only [Eis.J, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, σ.p_eq] at h
  rw [← plus_eq]
  exact LocalRingTheory.sup_le' (Ideal.comap_mono (Sh.pair_le.2 ⟨h.2.1, 𝔤.mul_mem_left _ h.2.2⟩)) (by simpa using h.1)

set_option maxHeartbeats 1000000 in
theorem at_good (H : IsReal Pa Th) {𝔤 c} (a : At Pa σ 𝔤 c) (gd : σ.eis.Good 𝔤) {t} (un : σ.eis.dL t ∉ 𝔤) :
    Line p (a.T (fun _ => true) (j + 2) ⊔ (RingHom.ker σ.π * σ.I).map a.f) (σ.I.map a.f) ((plus σ).map a.f) (a.f (σ.u j.succ t)) ∧
    ∀ x ∈ S.U₀, ∀ y ∈ S.U₀, a.f (σ.u j.succ x * S.der (specialPointMeasure σ) (S.kummerClass y) - σ.u j.succ y * S.der (specialPointMeasure σ) (S.kummerClass x)) ∈
      a.T (fun _ => true) (j + 2) ⊔ (RingHom.ker σ.π * σ.I).map a.f ⊔ (Ideal.span {(p : σ.B)} * σ.I).map a.f := by
  have := (Sh.spot_near σ).pComplete
  have hU := H.partI.hypU σ.large
  have hk {x} (h : x ∈ S.U₀) : S.kummerClass x ∈ S.homs (ZMod p) := (BaseChange₃.isKummer_kummerClass_of_hypU hU h.1).1
  obtain ⟨μ, u, m, -, r⟩ := a.exists_isRankStep_first_rank H fun _ => true
  obtain ⟨s, ord, d, -, st⟩ := r true
  rw [Function.update_eq_self (j.1 + 1) fun _ => true] at st
  have hr : IsRoot p F.q (a.f (σ.δ.chr (S.emb j.succ s)) - 1) :=
    LocalRingTheory.isRoot ((a.f.toMonoidHom.comp (Units.coeHom _)).comp (σ.δ.chr.comp ((S.emb j.succ).toMonoidHom.comp S.U.subtype))) ord
  have eI : σ.I.map a.f = Ideal.span (Set.range fun x : S.U => a.f (σ.δ.chr (S.emb j.succ x)) - 1) := by
    simp only [Spot.I, Fld.Lev.GlobalCharacterIdeal, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one]
    rw [Set.image_eq_range]; rfl
  simp only [← eI, if_true] at st d
  have le (I J K : Ideal a.R) : I ≤ CyclicPatchedModules.sat (I ⊔ J) K := le_iSup_of_le 0 (le_sup_left.trans Ideal.le_colon)
  have hi : a.T (fun _ => true) (j + 1) ⊔ σ.I.map a.f ≤ (RingHom.ker σ.π).map a.f := by
    refine sup_le (le_trans ?_ (Ideal.map_mono (low_le σ).1)) (Ideal.map_mono (low_le σ).2)
    rw [← a.X_low H, CyclicPatchedModules.At.X, CyclicPatchedModules.At.T₀]; exact le _ _ _
  clear r
  generalize a.T (fun _ => true) = T at *
  obtain ⟨m₀, m₁, -⟩ := moments m hU t.2
  have uw := u.isUnit.map (aug σ.B S.LevelClassGroup)
  have hq : (F.q : σ.B) ∈ maximalIdeal _ := by
    obtain ⟨e, h⟩ := hr.pow
    rw [h, pow_succ, Nat.cast_mul]; exact Ideal.mul_mem_left _ _ (PComplete.mem_maximalIdeal p _)
  have uw' : IsUnit (aug _ _ u.1 + F.q * S.int u.1 F.dε) := by
    rwa [← notMem_maximalIdeal, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hq), notMem_maximalIdeal]
  have eP : RingHom.ker σ.π ⊔ Ideal.span {aug _ _ μ + F.q * S.int μ F.dε} ⊔ Ideal.span {F.q * S.int μ F.dε} = plus σ := by
    rw [sup_right_comm, LocalRingTheory.sup_unit (y := aug _ _ (specialPointMeasure σ)) uw (mem_eq (add_mem (Ideal.mem_sup_left ((low_le σ).1 m₀)) self_mem) ?_), sup_right_comm]
    · exact LocalRingTheory.sup_unit uw' (OneModule₂.mem_sup.2 ⟨F.q * S.int u.1 F.dε, mem_eq (Ideal.mul_mem_left _ (F.q : σ.B) ((low_le σ).1 m₁)) (by rw [int_dε_mul]; ring)⟩)
    rw [map_mul]; ring
  replace eP := congrArg (Ideal.map a.f) eP
  rw [← map_sup', ← map_sup', map_add, map_mul, map_natCast, map_int μ isFn_dε, ← aug_mapCoeff, ← int_one] at eP
  have dl {x} (h : x ∈ S.U₀) : S.der μ (S.kummerClass x) - S.der (specialPointMeasure σ) (S.kummerClass x) * aug _ _ u.1 ∈ plus σ ⊔ Ideal.span {(p : σ.B)} := by
    obtain ⟨v, k⟩ := OneModule₂.mem_sup.1 (moments m hU h).2.2
    obtain ⟨w, e⟩ := der_mul u.1 (specialPointMeasure σ) (hk h)
    exact OneModule₂.mem_sup.2 ⟨v + w, Ideal.mem_sup_left (OneModule₂.mem_sup.2 ⟨S.der u.1 (S.kummerClass x), mem_eq ((low_le σ).1 k) (by linear_combination e)⟩)⟩
  have md {x} (h : x ∈ S.U₀) : a.f (S.der μ (S.kummerClass x)) = S.der (mapCoeff _ a.f μ) (S.kummerClass x) := map_int μ (isFn_val (hk h)) _
  have ut : IsUnit (S.der (mapCoeff _ a.f μ) (S.kummerClass t)) := by
    rw [← md t.2, ← notMem_maximalIdeal, ← Ideal.mem_comap, a.centre]
    refine fun k => un ?_
    have := (Ideal.mul_unit_mem_iff_mem _ uw).1 ((Submodule.sub_mem_iff_right _ k).1 (plus_le gd.le (dl t.2)))
    exact (𝔤.sub_mem_iff_left this).1 (𝔤.mem_of_dvd (σ.p_dvd_dL_sub_der_kummerClass H.partI t) (by simpa using plus_le gd.le self_mem))
  have mt := Ideal.mem_map_of_mem a.f (Sh.u_mem (σ := σ) j.succ t.2.1)
  simp only [Spot.u, a.f.map_sub, a.f.map_mul, a.f.map_one, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_natCast] at mt ⊢
  refine ⟨line (a := (⟨t, t.2.1⟩ : S.U)) st hr d ut mt le_sup_right hi eP, fun x hx y hy => ?_⟩
  have k {x} (h : x ∈ S.U₀) := Ideal.mem_map_of_mem a.f (dl h)
  simp +contextual only [← map_sup', map_natCast, a.f.map_sub, a.f.map_mul, md] at k
  exact law (a := (⟨t, t.2.1⟩ : S.U)) (b := ⟨x, hx.1⟩) (c := ⟨y, hy.1⟩) st hr d ut mt le_sup_right hi eP (uw.map a.f) (k hx) (k hy)

variable (P : Th.ComplexesTheorems) (s : σ.Seed)
include P

theorem generic : s.𝔢.IsPrime ∧ σ.eis.J ≤ s.𝔢 ∧ s.𝔢 ≤ (maximalIdeal s.D).comap s.ψ := by
  have pr := (Sh.smooth_prime (s.smooth P)).2
  have := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have le : s.𝔢 ≤ _ := Ideal.comap_mono (le_maximalIdeal this.ne_top)
  have si := s.site P (.inr (s.good P)) le
  refine ⟨Ideal.comap_isPrime _ _, ?_, le⟩
  simp [Eis.J, Ideal.span_le, Set.insert_subset_iff, Spot.Seed.𝔢, si.mapL, si.mapL', σ.p_eq, Ideal.mem_span_singleton_self]

theorem reg_seed [IsCNL R] {f : σ.B →+* R} (fl : f.Flat) (cen : (maximalIdeal R).comap f = ((maximalIdeal s.D).comap s.ψ).comap σ.π) {c}
    (hc : σ.π c ∉ s.𝔢) {e : ℕ} (hq : F.q = p ^ e) (k : ℕ) : Reg ((plus σ).map f ⊔ Ideal.span {(p : R) ^ (e + k)}) (f c) := by
  obtain ⟨pr, lo, hi⟩ := generic P s
  have gd := s.good P
  have si := s.site P (.inr gd) hi
  generalize (maximalIdeal s.D).comap s.ψ = 𝔥 at *
  have := gd.prime
  have key (Y : Set σ.B) (x) (h : ∀ y, σ.π x * y ∈ Ideal.span (σ.π '' Y) → EisensteinContinuation₃.MemAt 𝔥 (Ideal.span (σ.π '' Y)) y) :
      Reg ((RingHom.ker σ.π ⊔ Ideal.span Y).map f) (f x) := by
    rw [sup_comm, ← Ideal.comap_map_of_surjective' _ σ.onto, Ideal.map_span]
    refine fun r m => Ideal.map_comap_le (LocalRingTheory.colon_map fl (fun y m => Ideal.mem_comap.2 (of_memAt ?_)) m)
    obtain ⟨v, a, b⟩ := h (σ.π y) (by rwa [← map_mul])
    obtain ⟨v, rfl⟩ := σ.onto v
    exact ⟨v, by rwa [cen], by rwa [← map_mul] at b⟩
  have r₁ := key {aug _ _ (specialPointMeasure σ)} (S.int (specialPointMeasure σ) F.dε)
  have r₂ := key {aug _ _ (specialPointMeasure σ), S.int (specialPointMeasure σ) F.dε} p
  have r₃ := key {aug _ _ (specialPointMeasure σ), S.int (specialPointMeasure σ) F.dε, (p : σ.B)} c
  simp only [Set.image_insert_eq, Set.image_singleton, LocalRingTheory.sup_span_insert, ← map_sup', map_natCast, ← σ.L_eq, ← σ.L'_eq] at r₁ r₂ r₃
  have mL : σ.eis.L ∈ 𝔥 := gd.le (Ideal.subset_span (by simp))
  have mL' : σ.eis.L' ∈ 𝔥 := gd.le (Ideal.subset_span (by simp))
  have co := ConeAux.good_coordAt gd (Sh.smooth_at (by rw [σ.p_eq]; exact σ.smooth P) (gd.le (Ideal.subset_span (.inl rfl))))
  have prime {m : ℕ} (i : Fin m → Fin 3) (inj : Function.Injective i) : PrimeAt 𝔥 (Ideal.span (![(σ.eis.p : σ.Λ), σ.eis.L, σ.eis.L'] '' Set.range i)) := by
    rw [← Set.range_comp]
    exact ConeAux.primeAt_of_loc (ConeAux.coordAt_prime (co.imp fun _ h => h.comp inj))
  have p₁ : PrimeAt 𝔥 (Ideal.span {σ.eis.L}) := by simpa using prime ![1] (by decide)
  have p₂ : PrimeAt 𝔥 (Ideal.span {σ.eis.L, σ.eis.L'}) := by
    have := prime ![1, 2] (by decide)
    rwa [Matrix.range_cons_cons_empty, Set.image_pair] at this
  simp only [plus, ← map_sup', hq, map_mul, map_natCast]
  rw [Nat.cast_pow]
  refine reg_plus (cen.ge (show σ.π _ ∈ 𝔥 from σ.L'_eq ▸ mL')) (r₁ fun y m => (p₁.2 _ _ m).resolve_left fun ⟨v, no, m⟩ => ?_)
    (r₂ fun y m => (p₂.2 _ _ m).resolve_left fun ⟨v, no, m⟩ => ?_) (r₃ ?_) e k
  · obtain ⟨z, h⟩ := Ideal.mem_span_singleton.1 m
    obtain ⟨a, b, ne⟩ := gd.indep
    have k (a) := congr(Ideal.Quotient.mk 𝔥 (σ.eis.der a $h))
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 mL, Ideal.Quotient.eq_zero_iff_mem.2 mL'] at k
    refine this.mul_notMem no ne (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    simp only [map_mul, map_sub, Eis.dL]
    linear_combination Ideal.Quotient.mk 𝔥 (σ.eis.der a σ.eis.L) * k b - Ideal.Quotient.mk 𝔥 (σ.eis.der b σ.eis.L) * k a
  · have := si.dom
    have z : s.ψ v = 0 := by simpa [(Sh.smooth_prime (s.smooth P)).2.ne_zero] using (Sh.pair_le (K := RingHom.ker s.ψ)).2 ⟨si.mapL, si.mapL'⟩ m
    exact no (hi (by simp [Spot.Seed.𝔢, z]))
  rw [show Ideal.span {σ.eis.L, σ.eis.L', (p : σ.Λ)} = σ.eis.J by rw [Set.pair_comm, Set.insert_comm, Eis.J, σ.p_eq]]
  exact fun y m => si.generic y (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 ((pr.mem_or_mem (lo m)).resolve_left hc))

end ArtinAllFields.CyclicPatchedModules.Thickenings
