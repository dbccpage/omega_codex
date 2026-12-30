import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink
variable {P : Ideal Zb} {p : ℕ}

lemma ord_bot (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) [NumberField (⊥ : Fld)]
    (u : (⊥ : Fld)ˣ) (hu : (u : (⊥ : Fld)) = p) : ord (placeUnderMaximalIdeal₃ ⊥ P) u = 1 := by
  have e : (placeUnderMaximalIdeal₃ ⊥ P).asIdeal = Ideal.span {(p : 𝓞 (⊥ : Fld))} := Ideal.ext fun a => by
    obtain ⟨n, rfl⟩ := bot_int a
    rw [Ideal.mem_span_singleton]
    refine (under_bot hp hP h n).trans ⟨fun d => by simpa using map_dvd (Int.castRingHom _) d,
      fun ⟨c, hc⟩ => (under_bot hp hP h n).1 ?_⟩
    rw [hc]; exact Ideal.mul_mem_right _ _ ((nat_mem_under _ _ _).2 h)
  have := (placeUnderMaximalIdeal₃ ⊥ P).intValuation_singleton (by exact_mod_cast hp.ne_zero) e
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K := (⊥ : Fld))] at this
  rw [ord, hu, show (placeUnderMaximalIdeal₃ ⊥ P).valuation (⊥ : Fld) (p : (⊥ : Fld)) = _ from by simpa using this]
  simp

lemma moves (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hr : r.Prime)
    (hc : r.Coprime p) {y : Qb} (hy : y ^ r = p) : ∃ g ∈ Ine P, g y ≠ y := by
  by_contra! H
  have := nf ⊥
  have := fd_cyc hr.pos
  have := fd_adjoin y
  have y0 := root_ne hp hr.pos hy
  have hG : GalOver ⊥ (AutomorphyLiftingStatement.cyc r ⊔ IntermediateField.adjoin ℚ {y}) := by
    refine ⟨bot_le, fun g _ x hx => ?_⟩
    rw [mem_Gal_sup, mem_Gal_cyc, mem_Gal_adjoin] at hx ⊢
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx.1 _ (by rw [← map_pow, hz, map_one])]
      exact g.apply_symm_apply z
    · have e1 : g⁻¹ y = g⁻¹ y / y * y := by field_simp
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul x, hx.1 _ (ratio_pow hp hy), hx.2,
        ← e1]
      exact g.apply_symm_apply y
  let u : (⊥ : Fld)ˣ := Units.mk0 (p : (⊥ : Fld)) (by exact_mod_cast hp.ne_zero)
  have := dvd_ord hG (P := P) (fun g hg => mem_Gal_sup.2 ⟨mem_Gal_cyc.2 fun z hz =>
    inertia_fixes_root_of_unity hP hp h hc hz hg.1, mem_Gal_adjoin.2 (H g hg.1)⟩) (r := r) u (y := y)
    ((le_sup_right : _ ≤ AutomorphyLiftingStatement.cyc r ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ y))
    (by simpa [u] using hy)
  rw [ord_bot hP hp h u rfl] at this
  exact hr.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

lemma closed_of (x : Qb) (Q : Qb → Prop) : IsClosed {g : G | Q (g x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have := fd_adjoin x
  have o := (isOpen_Gal (IntermediateField.adjoin ℚ {x})).preimage (continuous_const_mul g⁻¹)
  refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun a ha hq => hg ?_
  have e : (g⁻¹ * a) x = x := mem_Gal_adjoin.1 ha
  have : a x = g x := by rw [← congrArg g e]; exact (g.apply_symm_apply _).symm
  simpa [this] using hq

lemma closed_Ine (P : Ideal Zb) : IsClosed (Ine P : Set G) := by
  have : (Ine P : Set G) = ⋂ x : Zb, {g : G | ∃ y : Zb, (y : Qb) = g x ∧ y - x ∈ P} := by
    ext g
    simp only [SetLike.mem_coe, mem_Ine, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun x => ⟨fun a => ⟨_, rfl, a⟩, fun ⟨y, e, a⟩ => ?_⟩
    rwa [show g • x = y from NumberField.RingOfIntegers.ext e.symm]
  rw [this]
  exact isClosed_iInter fun x => closed_of (x : Qb) fun t => ∃ y : Zb, (y : Qb) = t ∧ y - x ∈ P

lemma pow_root (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hc : r.Coprime p)
    {y : Qb} (hy : y ^ r = p) {g : G} (hg : g ∈ Ine P) (k : ℕ) : (g ^ k) y = (g y / y) ^ k * y := by
  have := root_ne hp (cop_pos hp hc) hy
  exact pow_apply_root (by field_simp) (inertia_fixes_root_of_unity hP hp h hc (ratio_pow hp hy) hg) k

lemma moves_all (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (y : ℕ → Qb) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r.Coprime p ∧ y r ^ r = p) : ∃ g ∈ Ine P, ∀ r ∈ S, g (y r) ≠ y r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert a S ha ih =>
    obtain ⟨g, hg, H⟩ := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨pa, ca, ya⟩ := hS a (Finset.mem_insert_self _ _)
    by_cases h0 : g (y a) = y a
    swap
    · exact ⟨g, hg, Finset.forall_mem_insert _ _ _ |>.2 ⟨h0, H⟩⟩
    obtain ⟨g', hg', m'⟩ := moves hP hp h pa ca ya
    refine ⟨g * g' ^ ∏ r ∈ S, r, mul_mem hg (pow_mem hg' _),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun e => m' ?_, fun r hr => ?_⟩⟩
    · have y0 := root_ne hp pa.pos ya
      replace e : (g' ^ ∏ r ∈ S, r) (y a) = y a := g.injective (e.trans h0.symm)
      rw [pow_root hP hp h ca ya hg', mul_eq_right₀ y0] at e
      have cop : a.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes pa (hS r (Finset.mem_insert_of_mem hr)).1).2 fun e => ha (e ▸ hr)
      exact (div_eq_one_iff_eq y0).1
        ((pow_eq_one_iff_of_coprime cop).1 ⟨ratio_pow hp ya, e⟩)
    · obtain ⟨-, cr, yr⟩ := hS r (Finset.mem_insert_of_mem hr)
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : ℕ => r) hr
      rw [AlgEquiv.mul_apply, pow_root hP hp h cr yr hg', hc, pow_mul, ratio_pow hp yr, one_pow,
        one_mul]
      exact H r hr

lemma exists_gen (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) : ∃ s, Gen P p s := by
  have ex : ∀ r : ℕ, ∃ y : Qb, 0 < r → y ^ r = p := fun r => by
    by_cases h0 : 0 < r
    · exact (IsAlgClosed.exists_pow_nat_eq (p : Qb) h0).imp fun _ a _ => a
    · exact ⟨0, fun a => absurd a h0⟩
  choose y hy using ex
  classical
  obtain ⟨s, hs, H⟩ := (closed_Ine P).isCompact.inter_iInter_nonempty
    (fun r : {r : ℕ // r.Prime ∧ r.Coprime p} => {g : G | g (y r) ≠ y r})
    (fun r => closed_of (y r) (· ≠ y r)) (fun S => by
      obtain ⟨g, hg, H⟩ := moves_all hP hp h y (S.image Subtype.val) (fun r hr => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨a.2.1, a.2.2, hy _ a.2.1.pos⟩)
      exact ⟨g, hg, Set.mem_iInter₂.2 fun r hr => H _ (Finset.mem_image_of_mem _ hr)⟩)
  refine ⟨s, hs, fun n hn z hz => ?_⟩
  have n0 := cop_pos hp hn
  have z0 := root_ne hp n0 hz
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_of_pow_and_pow_div_prime n0 (ratio_pow hp hz) fun r hr ⟨d, hd⟩ e => ?_
  have cr : r.Coprime p := Nat.Coprime.coprime_dvd_left ⟨d, hd⟩ hn
  rw [hd, Nat.mul_div_cancel_left _ hr.pos, div_pow, ← map_pow,
    div_eq_one_iff_eq (pow_ne_zero _ z0)] at e
  have hzd : (z ^ d) ^ r = p := by rw [← pow_mul, mul_comm, ← hd, hz]
  have e1 : (y r / z ^ d) ^ r = 1 := by
    rw [div_pow, hzd, hy r hr.pos, div_self (by exact_mod_cast hp.ne_zero)]
  refine Set.mem_iInter.1 H ⟨r, hr, cr⟩ ?_
  have e2 : y r = y r / z ^ d * z ^ d := by field_simp
  change s (y r) = y r
  rw [e2, map_mul, e, inertia_fixes_root_of_unity hP hp h cr e1 hs]

theorem tameStruct : TameStruct := fun _ _ hP hp h =>
  ⟨exists_gen hP hp h, fun A _ n σ N => tame_quot hP hp h A n σ N⟩

end LarsenPink
