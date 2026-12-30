import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.SelmerMatrixPencil
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A G R : Type} [CommRing A] [CommRing R] [CommGroup G] [TopologicalSpace G]

theorem exists_val (c : ℤ_[p]) : ∃ r, c = (PadicInt.toZMod c).val + p * r := by
  obtain ⟨r, h⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le (PadicInt.toZMod_spec c))
  exact ⟨r, by rw [← h, ZMod.natCast_val]; ring⟩

theorem map_padicInt_eq_toZMod_val (hp : (p : R) = 0) (φ : ℤ_[p] →+* R) (c) : φ c = (PadicInt.toZMod c).val := by
  obtain ⟨r, h⟩ := exists_val c
  rw [congrArg φ h, map_add, map_mul, map_natCast, map_natCast, hp, zero_mul, add_zero]

omit [Fact p.Prime] in
theorem dvd_iff {x y : A} : (p : A) ∣ x - y ↔ ∀ (R : Type) [CommRing R] (z : A →+* R), (p : R) = 0 → z x = z y :=
  ⟨fun ⟨r, h⟩ R _ z hp => by rw [← sub_eq_zero, ← map_sub, h, map_mul, map_natCast, hp, zero_mul],
    fun h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (h _ _ (Ideal.Quotient.mk_singleton_self (p : A))))⟩

section
variable [IsFiniteZpModule p G] [IsCNL A] [PComplete p A]

scoped instance isCompleteNoetherianLocal_iwasawa₃ : IsCNL (Iwasawa A G) := { }

theorem exists_diff {q : ℕ} (hq : p ∣ q) (c : G → Iwasawa A G) (h1 : c 1 = 0) (hc : ∀ g h, c (g * h) = c g + c h + q * c g * c h) :
    ∃ Δ : Iwasawa A G →+ Iwasawa A G, (∀ x y, Δ (x * y) = x * Δ y + y * Δ x + q * Δ x * Δ y) ∧
      (∀ a, Δ (algebraMap A _ a) = 0) ∧ ∀ g, Δ (of A g) = c g * of A g := by
  have hp := PComplete.mem_maximalIdeal p (Iwasawa A G)
  have hg : ∀ g, of A g - 1 ∈ maximalIdeal (Iwasawa A G) := fun g h => by simpa using h.map (aug A G)
  suffices ∀ (B : Type) [CommRing B] [IsCNL B] (ι : A →+* B) (χ : G →* B) (c : G → B), (p : B) ∈ maximalIdeal B →
      (∀ g, χ g - 1 ∈ maximalIdeal B) → c 1 = 0 → (∀ g h, c (g * h) = c g + c h + q * c g * c h) →
      ∃ Φ : Iwasawa A G →+* QuadraticAlgebra B 0 q, (∀ a, Φ (algebraMap A _ a) = ⟨ι a, 0⟩) ∧ ∀ g, Φ (of A g) = ⟨χ g, c g * χ g⟩ by
    obtain ⟨Φ, a, b⟩ := this _ (algebraMap A _) (of A) c hp hg h1 hc
    let re : QuadraticAlgebra (Iwasawa A G) 0 q →+* Iwasawa A G := ⟨⟨⟨(·.re), rfl⟩, fun _ _ => by simp⟩, rfl, fun _ _ => rfl⟩
    have e : ∀ x, x = (Φ x).re := RingHom.congr_fun (ringHom_ext' (F := .id _) (F' := re.comp Φ) _ hp hg
      (fun x => congrArg (·.re) (a x).symm) fun x => congrArg (·.re) (b x).symm)
    refine ⟨.mk' (fun x => (Φ x).im) (by simp), fun x y => ?_, fun x => congrArg (·.im) (a x), fun x => congrArg (·.im) (b x)⟩
    simp [← e, mul_comm]
  intro B _ _ ι χ c hp hg h1 hc
  let Q := QuadraticAlgebra B 0 q
  let I := (maximalIdeal B).map (algebraMap B Q)
  have : IsNoetherianRing Q := Algebra.FiniteType.isNoetherianRing B Q
  have : IsAdicComplete I Q := (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  obtain ⟨k, hk⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  have : IsAdicComplete I.radical Q := isAdicComplete_of_pow_le ((pow_one I).le.trans I.le_radical) hk
  have pI : (p : Q) ∈ I := by simpa using Ideal.mem_map_of_mem (algebraMap B Q) hp
  have ω : (⟨0, 1⟩ : Q) ∈ I.radical := ⟨2, I.mem_of_dvd ((Nat.cast_dvd_cast hq).trans ⟨⟨0, 1⟩, by ext <;> simp [sq, Q]⟩) pI⟩
  refine exists_ringHom ((algebraMap B Q).comp ι) I.radical (I.le_radical pI)
    ⟨⟨fun g => ⟨χ g, c g * χ g⟩, by rw [h1, map_one, zero_mul]; rfl⟩, fun g h => by ext <;> simp [hc, Q]; ring⟩ fun g => ?_
  convert add_mem (I.le_radical (Ideal.mem_map_of_mem (algebraMap B Q) (hg g))) (Ideal.mul_mem_left _ (algebraMap B Q (c g * χ g)) ω) using 1
  ext <;> simp [Q]
  ring

theorem der_eq_zero [FFinite p A] (hp : (p : R) = 0) {z : Iwasawa A G →+* R} {d} (hd : d ∈ Der z ∅)
    (hA : ∀ a, d (algebraMap A _ a) = 0) (hG : ∀ g, d (of A g) = 0) (x) : d x = 0 := by
  let := z.toAlgebra
  obtain ⟨d, rfl⟩ : ∃ D : Derivation ℤ (Iwasawa A G) R, ⇑D = d :=
    ⟨.mk' ⟨⟨d, hd.1⟩, fun n x => by
      rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]; exact map_zsmul (AddMonoidHom.mk' d hd.1) n x⟩ hd.2.1, rfl⟩
  obtain ⟨s, hs⟩ := FFinite.out (p := p) (A := Iwasawa A G)
  let N := Submodule.span (Iwasawa A G) (d '' s)
  have mem : ∀ x, d x ∈ N := fun x => by
    refine Subring.closure_induction (p := fun x _ => d x ∈ N) ?_ (by simp) (by simp) (fun _ _ _ _ a b => ?_) (fun _ _ a => ?_)
      (fun _ _ _ _ a b => ?_) (hs.ge (Subring.mem_top x))
    · rintro x (h | ⟨b, c, rfl⟩)
      · exact Submodule.subset_span ⟨x, h, rfl⟩
      · simp [Nat.cast_smul_eq_nsmul, hp]
    · rw [map_add]; exact add_mem a b
    · rw [map_neg]; exact neg_mem a
    · rw [d.leibniz]; exact add_mem (N.smul_mem _ b) (N.smul_mem _ a)
  have key : ∀ y ∈ augIdeal A (Set.univ : Set G), d y ∈ augIdeal A (Set.univ : Set G) • N := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨g, -, rfl⟩ := h; simp [hG]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul r y hy a => rw [smul_eq_mul, d.leibniz]; exact add_mem (Submodule.smul_mem _ _ a) (Submodule.smul_mem_smul hy (mem r))
  rw [← ker_aug] at key
  refine (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (RingHom.ker (aug A G)) N (Submodule.fg_span (s.finite_toSet.image _))
    (Submodule.span_le.2 ?_) ((le_maximalIdeal (RingHom.ker_ne_top _)).trans (maximalIdeal_le_jacobson _))).le (mem x)
  rintro _ ⟨y, -, rfl⟩
  simpa [hA] using key (y - algebraMap A _ (aug A G y)) (by simp)

end

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev}

structure IsTw (ξ : F.G → ZMod p) (z : Iwasawa A S.LevelClassGroup →+* R) (d : Iwasawa A S.LevelClassGroup → R) : Prop where
  der : d ∈ Der z ∅
  const : ∀ a, d (algebraMap A _ a) = 0
  chr : ∀ g, d (of A (S.toCl g)) = (ξ g).val * z (of A (S.toCl g))

theorem IsTw.unique [IsCNL A] [PComplete p A] [PerfectField (ResidueField A)] {ξ} {z : Iwasawa A S.LevelClassGroup →+* R} {d d'}
    (h : IsTw ξ z d) (h' : IsTw ξ z d') (hp : (p : R) = 0) (x) : d x = d' x :=
  have := FFinite.of_completeNoetherianLocal p A
  sub_eq_zero.1 (der_eq_zero hp (sub_mem h.1 h'.1) (fun a => by simp [h.const, h'.const])
    (fun g => by rw [← S.toCl_out g, Pi.sub_apply, h.chr, h'.chr, sub_self]) x)

variable (A) in
theorem exists_tw [IsCNL A] [PComplete p A] {q : ℕ} (hq : p ∣ q) (c : F.G → ℤ_[p]) (h0 : ∀ g ∈ clKer F.G S.set, c g = 0)
    (hc : ∀ g h, c (g * h) = c g + c h + q * c g * c h) : ∃ Δ : Iwasawa A S.LevelClassGroup →+ Iwasawa A S.LevelClassGroup,
      (∀ x y, Δ (x * y) = x * Δ y + y * Δ x + q * Δ x * Δ y) ∧ (∀ a, Δ (algebraMap A _ a) = 0) ∧
      (∀ g, Δ (of A (S.toCl g)) = algebraMap A _ (padicIntHom p A (c g)) * of A (S.toCl g)) ∧
      ∀ (R : Type) [CommRing R] (z : Iwasawa A S.LevelClassGroup →+* R), (p : R) = 0 → IsTw (fun g => PadicInt.toZMod (c g)) z fun x => z (Δ x) := by
  have e : ∀ g, c (S.out (S.toCl g)) = c g := fun g => by
    have := hc g (g⁻¹ * S.out (S.toCl g))
    rwa [mul_inv_cancel_left, h0 _ (QuotientGroup.eq.1 (S.toCl_out (S.toCl g)).symm), mul_zero, add_zero, add_zero] at this
  obtain ⟨Δ, h1, h2, h3⟩ := exists_diff hq (fun g : S.LevelClassGroup => algebraMap A (Iwasawa A S.LevelClassGroup) (padicIntHom p A (c (S.out g))))
    (by rw [← map_one S.toCl, e, h0 _ (one_mem _), map_zero, map_zero]) fun g h => by
      rw [show g * h = S.toCl (S.out g * S.out h) by simp, e, hc]; simp only [map_add, map_mul, map_natCast]
  refine ⟨Δ, h1, h2, fun g => by rw [h3, e], fun R _ z hp => ?_⟩
  have q0 : (q : R) = 0 := zero_dvd_iff.1 (hp ▸ Nat.cast_dvd_cast hq)
  refine ⟨⟨by simp, by simp [h1, q0], by simp⟩, by simp [h2], fun g => ?_⟩
  rw [h3, e, map_mul, ← map_padicInt_eq_toZMod_val hp (z.comp ((algebraMap A _).comp (padicIntHom p A)))]; rfl

theorem torsion_padic {η} (h : η ∈ S.homs ℤ_[p]) {g} (hg : IsOfFinOrder (S.toCl g)) : η g = 0 := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  rw [hf, (f.isOfFinOrder hg).eq_one']; rfl

variable (S) in
theorem exists_basis : ∃ (n : ℕ) (η : Fin n → F.G → ℤ_[p]) (γ : Fin n → F.G), (∀ i, η i ∈ S.homs ℤ_[p]) ∧
    ∀ (k : Type) [CommRing k], (p : k) = 0 → ∀ x ∈ S.homs k, (∀ g, IsOfFinOrder (S.toCl g) → x g = 0) →
      ∀ g, x g = ∑ i, x (γ i) * (PadicInt.toZMod (η i g)).val := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
  refine ⟨n, fun i g => (e (S.toCl g)).2.toAdd i, fun i => S.out (e.symm (1, .ofAdd (Pi.single i 1))),
    fun i => S.mem_homs_iff.2 ⟨.mk' (fun g => .ofAdd ((e g).2.toAdd i)) (by simp), fun _ => rfl⟩, fun k _ hp x hx h0 g => ?_⟩
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hx
  simp only [hf, S.toCl_out]
  obtain ⟨⟨t, v⟩, h⟩ := e.symm.surjective (S.toCl g)
  let φ : (Fin n → ℤ_[p]) →+ k := .mk' (fun v => (f (e.symm (1, .ofAdd v))).toAdd) fun a b => by
    rw [← toAdd_mul, ← map_mul, ← map_mul]; simp
  have ht : (f t).toAdd = 0 := by simpa [hf] using h0 (S.out t) (by rw [S.toCl_out]; exact t.2)
  have : (f (e.symm (t, v))).toAdd = φ v.toAdd := by
    rw [show (t, v) = (t, 1) * (1, v) by simp, map_mul, map_mul, toAdd_mul, he, ht, zero_add]; rfl
  rw [← h, this, e.apply_symm_apply]
  conv_lhs => rw [← Finset.univ_sum_single v.toAdd, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r, hr⟩ := exists_val (v.toAdd i)
  let φ' := φ.comp (AddMonoidHom.single (fun _ => ℤ_[p]) i)
  change φ' _ = φ' 1 * _
  rw [congrArg φ' hr, ← nsmul_eq_mul, ← nsmul_one, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, hp]
  ring

theorem exists_lift (hS : S.HasSplitArtinAndInjectiveUnits) (a : S.U₀) : ∃ η ∈ S.homs ℤ_[p], ∀ g, PadicInt.toZMod (η g) = S.kummerClass a g := by
  obtain ⟨n, η, γ, hη, h⟩ := exists_basis S
  refine ⟨∑ i, ((S.kummerClass a (γ i)).val : ℤ_[p]) • η i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hη i), fun g => ?_⟩
  rw [h _ (ZMod.natCast_self p) _ (BaseChange₃.isKummer_kummerClass_of_hypU hS a.2.1).1 a.2.2 g]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]

theorem exists_unit (hS : S.HasSplitArtinAndInjectiveUnits) {η} (h : η ∈ S.homs ℤ_[p]) : ∃ a : S.U₀, ∀ g, S.kummerClass a g = PadicInt.toZMod (η g) := by
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU hS (η := fun g => PadicInt.toZMod (η g)) ⟨by simp [h.1], fun g hg => by simp [h.2 g hg]⟩
  exact ⟨⟨a, ha, fun g hg => by simp [e, torsion_padic h hg]⟩, congrFun e⟩

theorem exists_sigma (hS : S.HasSplitArtinAndInjectiveUnits) : ∃ a : S.U₀, S.kummerClass a = F.σ := by
  obtain ⟨c, h, -, e, -⟩ := F.exists_cyc
  exact (exists_unit hS (h S)).imp fun a ha => funext fun g => (ha g).trans (e g)

theorem mem_span_kummerClass (hS : S.HasSplitArtinAndInjectiveUnits) (hp : (p : R) = 0) {x} (hx : x ∈ S.homs R) (h0 : ∀ g, IsOfFinOrder (S.toCl g) → x g = 0) :
    x ∈ Submodule.span R (Set.range fun (a : S.U₀) g => ((S.kummerClass a g).val : R)) := by
  obtain ⟨n, η, γ, hη, h⟩ := exists_basis S
  choose a ha using fun i => exists_unit hS (hη i)
  have : x = ∑ i, x (γ i) • fun g => ((S.kummerClass (a i) g).val : R) := funext fun g => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha] using h R hp x hx h0 g
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i, rfl⟩)

theorem torsion_of_wild (hS : S.Full) (deep : S.IsDeep) [CharP R p] {x} (hx : x ∈ S.homs R)
    (h0 : ∀ v, Wild v → ∀ g ∈ Dec v, x g = 0) (g) (hg : IsOfFinOrder (S.toCl g)) : x g = 0 := by
  let := ZMod.algebra R p
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ?_
  obtain ⟨η, hη, e⟩ := BaseChange₃.exists_lift hS (ψ := fun g => l (x g)) ⟨by simp [hx.1], fun g hg => by simp [hx.2 g hg]⟩
    fun w hw nd g hg _ => by
      let m : F.G := ⟨_, F.mover_mem w⟩
      have := hx.1 (m * g * m⁻¹) m
      rw [inv_mul_cancel_right, hx.1, h0 (F.prime w) ?_ (m * g * m⁻¹) ?_, zero_add, add_eq_left] at this
      · simp [this]
      · rw [Wild, ← F.mover_smul, Place.smul_mem_pPlaces]; exact (deep w hw).resolve_right nd
      · exact show _ ∈ (F.prime w).place.D from F.mover_smul w ▸ Place.conj_mem_D_smul.2 hg
  exact (congrFun e g).symm.trans (show PadicInt.toZMod (η g) = 0 by rw [torsion_padic hη hg, map_zero])

end ArtinAllFields.EisensteinContinuation₃.SelmerMatrixPencil
