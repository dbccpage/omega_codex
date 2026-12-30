import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E
open scoped Classical
section
variable {P ι κ M : Type} [Group P] [Fintype ι] [Fintype κ] [AddCommMonoid M] {A B C : Subgroup P} {r : ι → P} {s : κ → P}
def IsCosetRepresentatives₂ (r : ι → P) (A B : Subgroup P) : Prop := (∀ i, r i ∈ B) ∧ (∀ b ∈ B, ∃ i, (r i)⁻¹ * b ∈ A) ∧ ∀ i j, (r i)⁻¹ * r j ∈ A → i = j
theorem sum_eq_sum_of_isCosetRepresentatives (a : IsCosetRepresentatives₂ r A B) (b : IsCosetRepresentatives₂ s A B) (f : P → M) (h : ∀ x ∈ B, ∀ y ∈ A, f (x * y) = f x) : ∑ i, f (r i) = ∑ i, f (s i) := by
  choose φ e using fun i => b.2.1 _ (a.1 i)
  refine Fintype.sum_bijective φ ⟨fun i j o => a.2.2 i j (by simpa [o] using mul_mem (inv_mem (e i)) (e j)), fun j => (a.2.1 _ (b.1 j)).imp fun i o => b.2.2 _ _ (by simpa using mul_mem (e i) o)⟩ _ _ fun i => ?_
  rw [← h _ (b.1 _) _ (e i), mul_inv_cancel_left]
omit [Fintype ι] [Fintype κ] in
theorem isCosetRepresentatives_mul (a : IsCosetRepresentatives₂ r B C) (b : IsCosetRepresentatives₂ s A B) (l : A ≤ B) (l' : B ≤ C) : IsCosetRepresentatives₂ (fun x : ι × κ => r x.1 * s x.2) A C := ⟨fun _ => mul_mem (a.1 _) (l' (b.1 _)),
  fun x m => (a.2.1 x m).elim fun i o => (b.2.1 _ o).elim fun j u => ⟨(i, j), by simpa [mul_assoc] using u⟩, fun ⟨i, j⟩ ⟨i', j'⟩ o => by
    obtain rfl := a.2.2 i i' (by simpa [mul_assoc] using mul_mem (mul_mem (b.1 j) (l o)) (inv_mem (b.1 j')))
    rw [b.2.2 j j' (by simpa [mul_assoc] using o)]⟩
theorem isCosetRepresentatives_of_section {r : B ⧸ A.subgroupOf B → B} (h : ∀ q, r q = q) : IsCosetRepresentatives₂ (fun q => (r q).1) A B := ⟨fun q => (r q).2, fun b m => ⟨_, (QuotientGroup.eq (s := A.subgroupOf B)).1 (h (⟨b, m⟩ : B))⟩,
  fun i j o => (h i).symm.trans (((QuotientGroup.eq (s := A.subgroupOf B)).2 o).trans (h j))⟩
theorem exists_isCosetRepresentatives_card_eq (A B : Subgroup P) (h : A.relIndex B ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (r : ι → P), IsCosetRepresentatives₂ r A B ∧ Fintype.card ι = A.relIndex B :=
  have := Nat.finite_of_card_ne_zero h; ⟨_, .ofFinite _, _, isCosetRepresentatives_of_section Quotient.out_eq, (@Nat.card_eq_fintype_card _ (.ofFinite _)).symm⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {τ : Q →* Multiplicative ℤ_[p]} {I U O : Subgroup Q}
theorem relIndex_ne_zero_of_isOpen₂ (o : IsOpen (O : Set Q)) (U : Subgroup Q) : O.relIndex U ≠ 0 := have := O.quotient_finite_of_isOpen o; have : O.FiniteIndex := finiteIndex_of_finite_quotient; FiniteIndex.index_ne_zero
theorem isOpenNormalOfPrimePowerIndex_subgroupOf [O.Normal] (o : IsOpen (O : Set Q)) (h : ∀ u ∈ U, ∃ e, u ^ p ^ e ∈ O) : IsOpenNormalOfPrimePowerIndex p (O.subgroupOf U) := have := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen₂ o U)
  ⟨o.preimage continuous_subtype_val, inferInstance, IsPGroup.iff_card.1 fun q => QuotientGroup.induction_on q fun u : U => (h u u.2).imp fun _ => (QuotientGroup.eq_one_iff (u ^ p ^ _)).2⟩
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] in
theorem padicInt_eq_zero_of_forall_pow_dvd₆ {x : ℤ_[p]} (h : ∀ j, (p : ℤ_[p]) ^ j ∣ x) : x = 0 := (PadicInt.ext_of_toZModPow.1 fun j => by rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact Ideal.mem_span_singleton.2 (h j))
theorem eventually_level_inf_near_ker_inf (c : Continuous τ) (i : IsClosed (I : Set Q)) (o : IsOpen (O : Set Q)) : ∀ᶠ k in atTop, ∀ d ∈ I ⊓ LevelSubgroupAt τ k, ∃ d' ∈ I ⊓ τ.ker, d'⁻¹ * d ∈ O := by
  by_contra h
  choose k k1 d d1 d2 using fun n => (frequently_atTop.1 (not_eventually.1 h) n).imp fun k o => And.intro o.1 (not_forall₂.1 o.2)
  obtain ⟨x, m⟩ := exists_clusterPt_of_compactSpace (atTop.map d)
  have a : x ∈ I ⊓ τ.ker := ⟨i.mem_of_mapClusterPt m (.of_forall fun n => (d1 n).1), toAdd.injective (padicInt_eq_zero_of_forall_pow_dvd₆ fun j => mem_level_iff_pow_dvd.1 ((Subgroup.isClosed_of_isOpen _ (isOpen_level_of_continuous c)).mem_of_mapClusterPt m
    ((eventually_ge_atTop j).mono fun n l => mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ (l.trans (k1 n))).trans (mem_level_iff_pow_dvd.1 (d1 n).2)))))⟩
  obtain ⟨n, e⟩ := (mapClusterPt_iff_frequently.1 m _ ((o.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp))).exists
  exact d2 n ⟨x, a, e⟩
omit [CompactSpace Q] in
theorem exists_character_dvd_on_finite_not_dvd_on_ker (bg : NormsSupportedOn I τ) (k : ℕ) {S : Type} [Fintype S] (s : S → LevelSubgroupAt τ k) (c : Fintype.card S < p ^ k) : ∃ e : LevelSubgroupAt τ k →* Multiplicative ℤ_[p], Continuous e ∧ (∀ x, (p : ℤ_[p]) ∣ (e (s x)).toAdd) ∧ ∃ d : LevelSubgroupAt τ k, d.1 ∈ I ⊓ τ.ker ∧ ¬ (p : ℤ_[p]) ∣ (e d).toAdd := by
  obtain ⟨-, t, tI, t1, bg⟩ := bg
  obtain ⟨l, y, z, cl, yI, hz, n⟩ := bg k
  let e (i : Fin (p ^ k)) := l.comp (MulAut.conjNormal (t ^ i.1)).toMonoidHom
  obtain ⟨b, b1, i, o⟩ := Fintype.not_linearIndependent_iff.1 fun o : LinearIndependent (ZMod p) fun i x => (e i (s x)).toAdd.toZMod => c.not_ge (by simpa using o.fintype_card_le_finrank)
  obtain ⟨a, ha⟩ : ∃ a : _ → ℤ_[p], a = fun i => ((b i).val : ℤ_[p]) := ⟨_, rfl⟩
  have v (d) : ((∏ i, e i ^ (b i).val) d).toAdd = ∑ i, a i * (e i d).toAdd := by simp [ha, toAdd_prod]
  refine ⟨_, (continuous_finsetProd _ fun i _ => (cl.comp (r1_cc _)).pow (b i).val).congr fun d => (MonoidHom.finsetProd_apply (fun i => e i ^ (b i).val) _ d).symm, fun x => (r1_z _).1 (by simpa [v, ha] using congrFun b1 x), ?_⟩
  by_contra! h
  simp only [v] at h
  replace o : ¬ (p : ℤ_[p]) ∣ a i := fun u => o (by simpa [ha] using (r1_z _).2 u)
  refine n ((r1_z _).1 ?_)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let β := ZMod.finEquiv (p ^ k)
  have hβ : ∀ i : Fin (p ^ k), (β i).val = i := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ k))
    revert β; generalize p ^ k = N at *; subst e; exact fun _ => rfl
  have m : ∀ {d}, d ∈ I ⊓ τ.ker → d ∈ LevelSubgroupAt τ k := fun o => mem_level_iff_pow_dvd.2 (by simp [show τ _ = 1 from o.2])
  have := one_mem_of_translation_stable_of_isPGroup (G := Multiplicative (ZMod (p ^ k))) (.of_card (n := k) (by simp)) ⟨⟨⟨{x | ∀ d : LevelSubgroupAt τ k, d.1 ∈ I ⊓ τ.ker → ∑ q, x q * (l (MulAut.conjNormal (t ^ q.toAdd.val) d)).toAdd.toZMod = 0},
    fun a b d o => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, a d o, b d o, add_zero]⟩, by simp⟩, fun c _ a d o => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, a d o, mul_zero]⟩ (fun g x a d o => by
      rw [← a (MulAut.conjNormal (t ^ g⁻¹.toAdd.val) d) ⟨I.mul_mem (I.mul_mem (I.pow_mem tI _) o.1) (I.inv_mem (I.pow_mem tI _)), τ.normal_ker.conj_mem _ o.2 _⟩]
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun q => congrArg (fun a : Multiplicative ℤ_[p] => x (q * g) * PadicInt.toZMod a.toAdd) ?_
      rw [← MulAut.mul_apply, ← map_mul, ← pow_add]
      exact map_conjNormal_eq_of_inv_mul_mem l ((inv_pow_mul_pow_mem_level_iff t1 _ _).2 (by simp)) d) (x := fun q => (a (β.symm q.toAdd)).toZMod) (fun d o => by
      rw [← (r1_z _).2 (h d o), map_sum]
      exact (Fintype.sum_equiv (β.toEquiv.trans ofAdd) _ _ fun i => by simp [hβ, e]).symm) (fun e => o ((r1_z _).1 (by simpa using congrFun e (ofAdd (β i))))) ⟨y, m yI⟩ yI
  rw [← this, toAdd_prod, map_sum]
  exact Fintype.sum_equiv (β.toEquiv.trans ofAdd) _ _ fun i => by simp [hβ, show z i = MulAut.conjNormal (t ^ i.1) ⟨y, m yI⟩ from Subtype.ext (hz i)]
omit [CompactSpace Q] in
theorem exists_coprime_pow_fixes_padicInt_characters {g} {a b : Fin g → Q} (sf : IsProPSurfaceGroup p a b) (c : Monoid.End Q) (cc : Continuous c) (h : ∀ W ∈ 𝓝 (1 : Q), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (c ^ (m * n)) d ∈ W) : ∃ m, ¬ p ∣ m ∧ ∀ E : Q →* Multiplicative ℤ_[p], Continuous E → ∀ d, E ((c ^ m) d) = E d := by
  have : Finite {t : Q →* Multiplicative (ZMod p) // IsLocallyConstant t} := .of_injective (fun t => (t.1 ∘ a, t.1 ∘ b)) fun t u o => Subtype.ext ((sf.2.2 _ (.of_card (n := 1) (by simp)) (u.1 ∘ a) (u.1 ∘ b) (by simp [rel])).unique
    ⟨t.2, Prod.mk.inj o⟩ ⟨u.2, rfl, rfl⟩)
  obtain ⟨m, m0, w⟩ := h _ (eventually_all.2 fun t : {t : Q →* Multiplicative (ZMod p) // IsLocallyConstant t} => t.2.eventually_eq 1)
  have cp (n : ℕ) : Continuous (c ^ n :) := n.rec continuous_id fun _ o => o.comp cc
  have w1 (E : Q →* Multiplicative ℤ_[p]) (e : Continuous E) (n d) : (p : ℤ_[p]) ∣ (E ((c ^ (m * n)) d)).toAdd - (E d).toAdd := (r1_z _).1 (by
    let t := PadicInt.toZMod.toAddMonoidHom.toMultiplicative.comp E
    have := w n d ⟨t, (IsLocallyConstant.iff_eventually_eq _).2 fun x => (((isOpen_level_of_continuous (k := 1) e).preimage (continuous_const_mul x⁻¹)).eventually_mem (show x ∈ _ by simp)).mono fun y o =>
      (inv_mul_eq_one.1 (by rw [← map_inv, ← map_mul]; exact (r1_z _).2 (pow_one (p : ℤ_[p]) ▸ mem_level_iff_pow_dvd.1 o))).symm⟩
    rw [map_mul, map_inv, map_one, inv_mul_eq_one] at this
    rw [map_sub, sub_eq_zero]; exact this.symm)
  refine ⟨m, m0, fun E e d => toAdd.injective (sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₆ fun j => ?_))⟩
  induction j generalizing d with
  | zero => simp
  | succ j i =>
    choose D f using i
    have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    let G : Q →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (D d)) fun x y => congrArg ofAdd (show D _ = D x + D y from mul_left_cancel₀ p0 (by simp only [mul_add, ← f, map_mul, toAdd_mul]; ring))
    have cG : Continuous G := ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ p0)).isInducing.continuous_iff.2 (((continuous_toAdd.comp (e.comp (cp m))).sub (continuous_toAdd.comp e)).congr f)
    obtain ⟨n, n0, u⟩ := h _ ((isOpen_level_of_continuous (k := j + 1) e).mem_nhds (one_mem _))
    have s (n : ℕ) : (p : ℤ_[p]) ^ (j + 1) ∣ (E ((c ^ (m * n)) d)).toAdd - (E d).toAdd - p ^ j * (n * D d) := n.rec (by simp) fun n o => by
      have b := o.add ((pow_succ (p : ℤ_[p]) j).dvd.trans (mul_dvd_mul_left ((p : ℤ_[p]) ^ j) (w1 G cG n d)))
      refine (congrArg _ ?_).mpr b
      rw [Nat.mul_succ, add_comm, pow_add, Monoid.End.coe_mul, Function.comp, sub_eq_iff_eq_add.1 (f _)]
      simp [G]; ring
    have b := mem_level_iff_pow_dvd.1 (u m d)
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub, mul_comm n] at b
    have := (dvd_sub_right b).1 (s n)
    rw [f]
    rw [pow_succ, mul_dvd_mul_iff_left p0] at this ⊢
    exact (PadicInt.prime_p.dvd_or_dvd this).resolve_left fun o => n0 ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using (r1_z _).2 o))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
