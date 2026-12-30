import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointFamily.SimultaneousPreimages
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Main
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFieldsProofs.SimultaneousPreimages
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {O P : Type} [CommRing O] [CommRing P] [IsLocalRing P] [Algebra O P]

theorem approx (A : Subalgebra O P) (s : Set P) (hs : s ⊆ A) (hm : maximalIdeal P = Ideal.span s)
    (h0 : ∀ x, ∃ q ∈ A, x - q ∈ maximalIdeal P) (k : ℕ) (x : P) : ∃ q ∈ A, x - q ∈ maximalIdeal P ^ k := by
  have h1 : ∀ y ∈ maximalIdeal P, ∃ q ∈ A, q ∈ maximalIdeal P ∧ y - q ∈ maximalIdeal P ^ 2 := by
    intro y hy
    rw [hm] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · exact fun a ha => ⟨a, hs ha, hm ▸ Ideal.subset_span ha, by simp⟩
    · exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    · rintro a b - - ⟨q, hq, mq, e⟩ ⟨r, hr, mr, e'⟩
      exact ⟨q + r, add_mem hq hr, add_mem mq mr, by rw [add_sub_add_comm]; exact add_mem e e'⟩
    · rintro b a - ⟨q, hq, mq, e⟩
      obtain ⟨b', hb, eb⟩ := h0 b
      refine ⟨b' * q, mul_mem hb hq, Ideal.mul_mem_left _ _ mq, ?_⟩
      rw [smul_eq_mul, show b * a - b' * q = b * (a - q) + (b - b') * q by ring, pow_two]
      exact add_mem (Ideal.mul_mem_left _ _ (by rwa [← pow_two])) (Ideal.mul_mem_mul eb mq)
  induction k generalizing x with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, e⟩ := ih x
    suffices ∀ y ∈ maximalIdeal P ^ k, ∃ q ∈ A, y - q ∈ maximalIdeal P ^ (k + 1) by
      obtain ⟨r, hr, e'⟩ := this _ e
      exact ⟨q + r, add_mem hq hr, by rwa [← sub_sub]⟩
    intro y hy
    clear e hq q ih x
    induction k generalizing y with
    | zero => obtain ⟨q, hq, e⟩ := h0 y; exact ⟨q, hq, by simpa using e⟩
    | succ k ih =>
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) ?_
      · obtain ⟨q, hq, e⟩ := ih a ha
        obtain ⟨r, hr, mr, e'⟩ := h1 b hb
        refine ⟨q * r, mul_mem hq hr, ?_⟩
        rw [show a * b - q * r = (a - q) * r + a * (b - r) by ring]
        refine add_mem ?_ ?_
        · rw [pow_succ _ (k + 1)]; exact Ideal.mul_mem_mul e mr
        · rw [show k + 1 + 1 = k + 2 from rfl, pow_add]; exact Ideal.mul_mem_mul ha e'
      · rintro a b ⟨q, hq, e⟩ ⟨r, hr, e'⟩
        exact ⟨q + r, add_mem hq hr, by rw [add_sub_add_comm]; exact add_mem e e'⟩
end

theorem maximalIdeal_eq {O σ : Type} [CommRing O] [IsLocalRing O] [Fintype σ] (ϖ : O) (hm : maximalIdeal O = Ideal.span {ϖ}) :
    maximalIdeal (MvPowerSeries σ O) = Ideal.span (insert (MvPowerSeries.C ϖ) (Set.range MvPowerSeries.X)) := by
  rw [CA.maximalIdeal_mvPowerSeries]
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
  · rw [Ideal.mem_comap, hm, Ideal.mem_span_singleton'] at hf
    obtain ⟨a, ha⟩ := hf
    have : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ O)) := by
      have h := (CA.mem_span_X_pow 1 (Finset.univ : Finset σ) (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))).2 fun d hd => by
        obtain rfl : d = 0 := Finsupp.ext fun j => Nat.lt_one_iff.1 (hd j (Finset.mem_univ j))
        simp
      simpa using h
    rw [← sub_add_cancel f (MvPowerSeries.C (MvPowerSeries.constantCoeff f)), ← ha, map_mul]
    rw [← ha, map_mul] at this
    exact add_mem (Ideal.span_mono (Set.subset_insert _ _) this)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rintro x (rfl | ⟨i, rfl⟩) <;> simp [hm]

theorem isCompleteNoetherianLocal_mvPowerSeries {O : Type} [CommRing O] [CA.IsCNL O] (σ : Type) [Finite σ] :
    CA.IsCNL (MvPowerSeries σ O) := {}

set_option maxHeartbeats 1000000 in
theorem basePointFamily_of (L7 : ST.lemma7a (p := p)) : ST.crystallineFamilyExistence (p := p) := by
  classical
  intro C ws Vs Vinf S hS h71 hne 𝒦 _ h𝒦 hb n₁ hn₁ I _ E ϖ hϖ
  have : FiniteDimensional ℚ_[p] E := hϖ.1
  have : Infinite S := hS.to_subtype
  choose Zn wn ρn zn hF hcr hth hwn hdim using fun n : S => L7 C 𝒦 h𝒦 (ws n) (Vs n) (hb n n.2) I E ϖ hϖ
  obtain ⟨Γ, hΓ⟩ := exists_gens 𝒦.fixingSubgroup 𝒦.fixingSubgroup_isOpen
  let ι := Unit ⊕ (I × Fin C.N) ⊕ (I × Γ × Fin (2 * C.b + 1) × Fin (2 * C.b + 1))
  cases nonempty_fintype ι
  let P := MvPowerSeries ι (IntegerSubring₂ E)
  have : CA.IsCNL P := isCompleteNoetherianLocal_mvPowerSeries ι
  have div : ∀ (n : S) (a : (Zn n).R), a ∈ piM ϖ (Zn n) →
      ∃ c ∈ maximalIdeal (Zn n).R, algebraMap (IntegerSubring₂ E) (Zn n).R ϖ * c = a :=
    fun n a h => Ideal.mem_span_singleton_mul.1 h
  choose cw mw ew using fun n => div n _ (hF n).hw
  choose cz mz ez using fun n u i => div n _ ((hF n).hz u i)
  choose cr mr er using fun n u s i j => div n _ ((hF n).hrep u s i j)
  let xs : ∀ n : S, ι → (Zn n).R := fun n =>
    Sum.elim (fun _ => cw n) (Sum.elim (fun a => cz n a.1 a.2) fun a => cr n a.1 a.2.1.1 a.2.2.1 a.2.2.2)
  choose φ hφ using fun n : S => CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (Zn n).R) (xs n) (by
    rintro (_ | _ | _)
    exacts [mw n, mz n _ _, mr n _ _ _ _])
  let φ' : ∀ n : S, P →+* (Zn n).R := fun n => (φ n).toRingHom
  let π : P := algebraMap (IntegerSubring₂ E) P ϖ
  have eπ : ∀ n, φ' n π = algebraMap (IntegerSubring₂ E) (Zn n).R ϖ := fun n => (φ n).commutes ϖ
  have hp3 : ϖ ^ 3 ∣ (p : IntegerSubring₂ E) := hϖ.2.2.2.2.2
  have hπ : ∀ n, φ' n π ≠ 0 := fun n h0 => by
    obtain ⟨c, hc⟩ := hp3
    have := congrArg (algebraMap (IntegerSubring₂ E) (Zn n).R) hc
    rw [map_natCast, map_mul, map_pow, ← eπ n, h0, zero_pow (by omega : (3 : ℕ) ≠ 0), zero_mul] at this
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 this)
  have hpm : ∀ n : S, (p : (Zn n).R) ∈ maximalIdeal (Zn n).R := fun n => by
    exact (mem_maximalIdeal _).2 (Zn n).p_nonunit
  have hR : ∀ u s i j, ∃ r : P, ∀ n, φ' n π * φ' n r = (ρn n u s - 1) i j := fun u =>
    exists_common φ' hpm π hπ Γ hΓ (fun n => ρn n u) (fun n => (hF n).lift u)
      (fun n s i j => ⟨_, eπ n ▸ er n u s i j⟩)
      fun γ hγ i j => ⟨MvPowerSeries.X (.inr (.inr (u, ⟨γ, hγ⟩, i, j))), fun n => by
        rw [eπ, show φ' n (MvPowerSeries.X _) = _ from hφ n _]; exact er n u γ i j⟩
  choose cR hcR using hR
  have ecR : ∀ n u s i j, φ' n (cR u s i j) = cr n u s i j := fun n u s i j =>
    mul_left_cancel₀ (hπ n) ((hcR u s i j n).trans (eπ n ▸ (er n u s i j).symm))
  have surj : ∀ n, Function.Surjective (φ' n) := fun n a => by
    obtain ⟨r, hr⟩ := closed_range (ν := Unit) (Z := fun _ => (Zn n).R) (fun _ => φ' n) (fun _ => a) fun F k => by
      obtain ⟨q, hq, hk⟩ := (hF n).gen a k
      obtain ⟨r, rfl⟩ := Algebra.adjoin_le (S := (φ n).range) (by
        rintro c (h | ⟨u, i, h⟩ | ⟨u, s, i, j, h⟩)
        · exact ⟨MvPowerSeries.X (.inl ()), (hφ n _).trans (mul_left_cancel₀ (eπ n ▸ hπ n) ((ew n).trans h.symm))⟩
        · exact ⟨MvPowerSeries.X (.inr (.inl (u, i))), (hφ n _).trans (mul_left_cancel₀ (eπ n ▸ hπ n) ((ez n u i).trans h.symm))⟩
        · exact ⟨cR u s i j, (ecR n u s i j).trans (mul_left_cancel₀ (eπ n ▸ hπ n) ((er n u s i j).trans h.symm))⟩) hq
      exact ⟨r, fun _ _ => hk⟩
    exact ⟨r, hr ()⟩
  let K : Set S → Ideal P := fun T => ⨅ n ∈ T, RingHom.ker (φ' n)
  have mK : ∀ T a, a ∈ K T ↔ ∀ n ∈ T, φ' n a = 0 := fun T a => by simp [K, RingHom.mem_ker]
  obtain ⟨J, ⟨T, hT, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian P P)
    {J | ∃ T : Set S, T.Infinite ∧ J = K T} ⟨_, Set.univ, Set.infinite_univ, rfl⟩
  have hsub : ∀ T' : Set S, T' ⊆ T → T'.Infinite → ∀ a, (∀ n ∈ T', φ' n a = 0) → a ∈ K T := fun T' h hi a ha =>
    (eq_of_le_of_not_lt (show K T ≤ K T' from fun b hb => (mK _ _).2 fun n hn => (mK _ _).1 hb n (h hn))
      (hmax _ ⟨T', hi, rfl⟩)).ge ((mK _ _).2 ha)
  have prime : (K T).IsPrime := by
    refine ⟨fun e => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨n, hn⟩ := hT.nonempty
      exact one_ne_zero ((map_one (φ' n)).symm.trans ((mK _ _).1 (e ▸ Submodule.mem_top) n hn))
    · by_cases h : {n ∈ T | φ' n a = 0}.Infinite
      · exact .inl (hsub _ (fun n hn => hn.1) h a fun n hn => hn.2)
      · refine .inr (hsub {n ∈ T | φ' n b = 0} (fun n hn => hn.1) ?_ b fun n hn => hn.2)
        refine ((hT.sdiff (Set.not_infinite.1 h))).mono fun n hn => ⟨hn.1, ?_⟩
        exact (mul_eq_zero.1 ((map_mul (φ' n) a b).symm.trans ((mK _ _).1 hab n hn.1))).resolve_left fun e => hn.2 ⟨hn.1, e⟩
  let R := P ⧸ K T
  let mk : P →+* R := Ideal.Quotient.mk (K T)
  let ψ : ∀ n : T, R →+* (Zn n.1).R := fun n =>
    Ideal.Quotient.lift (K T) (φ' n.1) fun a ha => (mK _ _).1 ha n.1 n.2
  have eψ : ∀ n a, ψ n (mk a) = φ' n.1 a := fun _ _ => rfl
  have sψ : ∀ n, Function.Surjective (ψ n) := fun n a => (surj n.1 a).imp' mk fun _ h => h
  have inj : ∀ x : R, (∀ n, ψ n x = 0) → x = 0 := fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mK _ _).2 fun n hn => hx ⟨n, hn⟩)
  obtain ⟨n₀, hn₀⟩ := hT.nonempty
  let t₀ : T := ⟨n₀, hn₀⟩
  have : CA.IsCNL R := CA.isCNL_of_surjective_of_nontrivial mk Ideal.Quotient.mk_surjective
  have : CharZero R := charZero_of_inj_zero fun m hm =>
    Nat.cast_eq_zero.1 ((map_natCast (ψ t₀) m).symm.trans ((congrArg (ψ t₀) hm).trans (map_zero _)))
  have loc : ∀ n, IsLocalHom (ψ n) := fun n => IsLocalHom.of_surjective _ (sψ n)
  have : Finite (ResidueField R) :=
    have := loc t₀
    Finite.of_injective _ (ResidueField.map (ψ t₀)).injective
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) R) := isLocalHom_of_finite _
  let Z : Dom E := Dom.mk R
  have hlin : ∀ n o, ψ n (algebraMap (IntegerSubring₂ E) R o) = algebraMap (IntegerSubring₂ E) (Zn n.1).R o := fun n o => (φ n.1).commutes o
  let π' : Z.R := algebraMap (IntegerSubring₂ E) R ϖ
  have eπ' : ∀ n, ψ n π' = φ' n.1 π := fun n => rfl
  let w : Z.R := π' * mk (MvPowerSeries.X (.inl ()))
  let z : I → Fin C.N → Z.R := fun u i => 1 + π' * mk (MvPowerSeries.X (.inr (.inl (u, i))))
  let ρ : I → 𝒦.fixingSubgroup → ArtinAllFields.Gal.Mat (2 * C.b) Z.R := fun u s =>
    1 + Matrix.of fun i j => π' * mk (cR u s i j)
  have ρe : ∀ u s i j, (ρ u s - 1) i j = π' * mk (cR u s i j) := fun u s i j => by simp [ρ]
  have ew' : ∀ n, ψ n w = wn n.1 := fun n => by
    rw [map_mul, eψ, eπ', eπ]; exact (congrArg _ (hφ n.1 _)).trans (ew n.1)
  have ez' : ∀ n u i, ψ n (z u i) = zn n.1 u i := fun n u i => by
    rw [map_add, map_one, map_mul, eψ, eπ', eπ, ← eq_sub_iff_add_eq']
    exact (congrArg _ (hφ n.1 _)).trans (ez n.1 u i)
  have eρ' : ∀ n u s i j, ψ n (ρ u s i j) = ρn n.1 u s i j := fun n u s i j => by
    have h := congrArg (ψ n) (ρe u s i j)
    rw [map_mul, eψ, eπ', hcR u s i j n.1, Matrix.sub_apply, Matrix.sub_apply, map_sub] at h
    by_cases e : i = j <;> simpa [Matrix.one_apply, e] using h
  have eρm : ∀ n u s, (ρ u s).map (ψ n) = ρn n.1 u s := fun n u s => Matrix.ext (eρ' n u s)
  have hmm : ∀ a : P, φ' n₀ a ∈ maximalIdeal (Zn n₀).R → mk a ∈ maximalIdeal R := fun a h =>
    (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (hu.map (ψ t₀))
  have hwM : w ∈ piM ϖ Z := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (hmm _ ((hφ n₀ _).symm ▸ mw n₀))
  have hzM : ∀ u i, z u i - 1 ∈ piM ϖ Z := fun u i => by
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmm _ ((hφ n₀ _).symm ▸ mz n₀ u i))
  have hρM : ∀ u s i j, (ρ u s - 1) i j ∈ piM ϖ Z := fun u s i j => by
    rw [ρe]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmm _ ((ecR n₀ u s i j).symm ▸ mr n₀ u s i j))
  have cont : ∀ u i j k (t : 𝒦.fixingSubgroup),
      ∀ᶠ t' in nhds t, (ρ u t' - ρ u t) i j ∈ maximalIdeal R ^ k := by
    intro u i j k t
    let Jf : Finset T × ℕ → Ideal R := fun x => ⨅ n ∈ x.1, (maximalIdeal (Zn n.1).R ^ x.2).comap (ψ n)
    have mJ : ∀ x y, y ∈ Jf x ↔ ∀ n ∈ x.1, ψ n y ∈ maximalIdeal (Zn n.1).R ^ x.2 := fun x y => by simp [Jf]
    obtain ⟨⟨F, l⟩, hl⟩ := CA.chevalley Jf (fun a b => ⟨(a.1 ∪ b.1, max a.2 b.2),
      fun y hy => (mJ _ _).2 fun n hn => Ideal.pow_le_pow_right (le_max_left _ _) ((mJ _ _).1 hy n (Finset.mem_union_left _ hn)),
      fun y hy => (mJ _ _).2 fun n hn => Ideal.pow_le_pow_right (le_max_right _ _) ((mJ _ _).1 hy n (Finset.mem_union_right _ hn))⟩)
      (eq_bot_iff.2 fun y hy => (Ideal.mem_bot).2 (inj y fun n => by
        have := fun k => (mJ ({n}, k) y).1 (Ideal.mem_iInf.1 hy _) n (Finset.mem_singleton_self n)
        have e := Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (Zn n.1).R).ne_top
        exact (Ideal.mem_bot).1 (e ▸ Ideal.mem_iInf.2 this))) k
    refine ((Filter.eventually_all_finset F).2 fun n _ => eventually_entry ((hF n.1).lift u).cont l t).mono fun t' ht => ?_
    refine hl ((mJ _ _).2 fun n hn => ?_)
    rw [Matrix.sub_apply, map_sub, eρ', eρ']
    exact ht n hn i j
  suffices hSF : DilationQuotientFamily C 𝒦 ϖ Z w ρ z by
    refine ⟨Z, w, ρ, z, hSF, ?_, ?_⟩
    ·
      intro a ha
      refine inj a fun n => hcr n.1 _ fun b hb => ?_
      let b' : Z.Pt :=
        ⟨b.f.comp (ψ n), fun o => by rw [RingHom.comp_apply, hlin]; exact b.lin o, fun x => b.le _,
          fun x hx => b.lt _ fun hu => hx ((loc n).map_nonunit x hu)⟩
      refine ha b' ?_
      obtain ⟨w', e1, e2, e3, e4⟩ := hb
      have ept : ∀ u, pt (ρ u) b' = pt (ρn n.1 u) b := fun u => funext fun s => by
        refine Matrix.ext fun i j => ?_
        exact congrArg b.f (eρ' n u s i j)
      refine ⟨w', (congrArg b.f (ew' n)).trans e1, e2, e3, fun u => ?_⟩
      rw [ept]
      simp only [show ∀ i, b'.f (z u i) = b.f (zn n.1 u i) from fun i => congrArg b.f (ez' n u i)]
      exact e4 u
    · have thr : ∀ n : T, ThroughV C w ρ z (ws n.1) (Vs n.1) (basePointMarks C 𝒦) := fun n => by
        obtain ⟨b, e1, e2, e3⟩ := hth n.1
        refine ⟨⟨b.f.comp (ψ n), fun o => by rw [RingHom.comp_apply, hlin]; exact b.lin o, fun x => b.le _,
          fun x hx => b.lt _ fun hu => hx ((loc n).map_nonunit x hu)⟩, ?_, ?_, ?_⟩
        · exact (congrArg b.f (ew' n)).trans e1
        · rw [← e2]; exact funext fun u => funext fun s => Matrix.ext fun i j => congrArg b.f (eρ' n u s i j)
        · exact fun u i => (congrArg b.f (ez' n u i)).trans (e3 u i)
      have hinf : {n | n ∈ S ∧ ThroughV C w ρ z (ws n) (Vs n) (basePointMarks C 𝒦)}.Infinite :=
        (hT.image Subtype.val_injective.injOn).mono (by rintro _ ⟨n, hn, rfl⟩; exact ⟨n.2, thr ⟨n, hn⟩⟩)
      have h := h71 𝒦 inferInstance h𝒦 I E ϖ hϖ Z w ρ z
        hSF hinf
      refine ⟨h.1 n₁ hn₁, h.2, ?_⟩
      let a : R := w - ((ws n₀ : ℕ) : R)
      obtain ⟨m, hm, hmn⟩ := (hT.sdiff (Set.finite_singleton n₀)).nonempty
      have a0 : a ≠ 0 := fun e => by
        have := congrArg (ψ ⟨m, hm⟩) e
        rw [map_zero, map_sub, ew', map_natCast, hwn, sub_eq_zero] at this
        exact hne _ m.2 _ n₀.2 (fun e => hmn (Subtype.ext e)) (Nat.cast_injective this)
      have hk : Ideal.span {a} ≤ RingHom.ker (ψ t₀) := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, ew', map_natCast, hwn, sub_self]
      have h1 : ringKrullDim (R ⧸ Ideal.span {a}) + 1 ≤ ringKrullDim R :=
        ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero a0)
      have h2 : ringKrullDim (Zn n₀).R ≤ ringKrullDim (R ⧸ Ideal.span {a}) :=
        ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ (ψ t₀) fun x hx => hk hx)
          (Ideal.Quotient.lift_surjective_of_surjective _ _ (sψ t₀))
      calc ((crystallineFamilyDimension C 𝒦 I + 2 : ℕ) : WithBot ℕ∞) = ((crystallineFamilyDimension C 𝒦 I + 1 : ℕ) : WithBot ℕ∞) + 1 := by push_cast; rw [add_assoc]; rfl
        _ ≤ ringKrullDim R := (add_le_add_left ((hdim n₀).trans h2) 1).trans h1
  refine ⟨fun u => ⟨fun g h => ?_, ?_, fun s i j => ?_⟩, hwM, hzM, hρM, ?_⟩
  · refine Matrix.ext fun i j => sub_eq_zero.1 (inj _ fun n => ?_)
    rw [map_sub, eρ', ((hF n.1).lift u).mul, ← eρm n u g, ← eρm n u h, ← Matrix.map_mul, Matrix.map_apply, sub_self]
  · refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => ?_⟩
    refine ((Filter.eventually_all).2 fun i => (Filter.eventually_all).2 fun j => cont u i j k t).mono fun t' ht => ?_
    rw [Matrix.matrix_eq_sum_single (ρ u t' - ρ u t)]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [show Matrix.single i j ((ρ u t' - ρ u t) i j) = ((ρ u t' - ρ u t) i j) • Matrix.single i j (1 : R) by simp,
      ringJacobson_eq_maximalIdeal]
    exact Submodule.smul_mem_smul (ht i j) Submodule.mem_top
  · exact (mem_maximalIdeal _).1 (Ideal.mul_le_right (hρM u s i j))
  · intro a k
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hm : maximalIdeal (IntegerSubring₂ E) = Ideal.span {ϖ} := by
      refine le_antisymm (fun o ho => Ideal.mem_span_singleton.2 (hϖ.2.2.2.2.1 o (DomainFamilyAlgebra.not_isUnit.1 ho))) ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact DomainFamilyAlgebra.not_isUnit.2 hϖ.2.2.2.1
    let A := Algebra.adjoin (IntegerSubring₂ E) (Set.range (MvPowerSeries.X : ι → P))
    obtain ⟨q, hq, hk⟩ := approx A _ (Set.insert_subset (A.algebraMap_mem ϖ) Algebra.subset_adjoin)
      (maximalIdeal_eq ϖ hm) (fun x => ⟨algebraMap (IntegerSubring₂ E) P (MvPowerSeries.constantCoeff x), A.algebraMap_mem _, by
        rw [CA.maximalIdeal_mvPowerSeries, Ideal.mem_comap, MvPowerSeries.algebraMap_apply]; simp⟩) k a
    refine ⟨mk q, ?_, ?_⟩
    · have hmem : Ideal.Quotient.mkₐ (IntegerSubring₂ E) (K T) q ∈ A.map (Ideal.Quotient.mkₐ (IntegerSubring₂ E) (K T)) := ⟨q, hq, rfl⟩
      rw [AlgHom.map_adjoin] at hmem
      refine Algebra.adjoin_mono ?_ hmem
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rcases v with _ | ⟨u, i⟩ | ⟨u, γ, i, j⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨u, i, (add_sub_cancel_left _ _).symm⟩)
      · refine .inr (.inr ⟨u, γ.1, i, j, ?_⟩)
        rw [ρe]
        refine congrArg (π' * ·) (sub_eq_zero.1 (inj _ fun n => ?_))
        rw [map_sub, sub_eq_zero]
        exact ((hφ n.1 _).trans (ecR n.1 u γ.1 i j).symm)
    · rw [← map_sub]
      exact Ideal.pow_right_mono (show (maximalIdeal P).map mk ≤ maximalIdeal R from Ideal.map_le_iff_le_comap.2 fun x hx =>
        (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx ((IsLocalHom.of_surjective mk Ideal.Quotient.mk_surjective).map_nonunit x hu)) k
        (Ideal.map_pow mk _ k ▸ Ideal.mem_map_of_mem mk hk)

end ArtinAllFieldsProofs.SimultaneousPreimages
end
