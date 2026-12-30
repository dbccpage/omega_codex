import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.Families
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.ZariskiDensity
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.Blocks
noncomputable section
namespace ArtinSoluble.G.Real
open R Charts Char Ctx
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' : Type} {χ χ' ψ : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {S Z : Set (Place p)} {k : ℕ} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
open MvPolynomial (aeval)
open CharacterDominance (Triv IsAdd)
variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] {γ : 𝔾 p → T}

theorem smallCh {ρ : T →* C.Oˣ} (h : HasSmallOneUnitValues ρ) : CharacterDominance.HasSmallValues ρ :=
  h.imp fun _ ⟨s, h⟩ => ⟨s, fun t => (h t).elim fun x e => ⟨1 + x, by rw [add_sub_cancel_left]; exact e.1, e.2.symm⟩⟩

theorem fam_of_add {σ : Type} {a : σ → 𝔾 p → ℤ_[p]} {W : σ → Set (Place p)} (h : ∀ s, IsAdd L S (W s) (a s)) (hw : ∀ s i, w i ∈ W s) :
    Fam L w S fun g => Multiplicative.ofAdd (a · g) :=
  ⟨fun g a x b => funext fun s => (h s).1 g a x b, continuousOn_iff_continuous_restrict.2 (continuous_pi fun s => (h s).2),
    fun v n g a b => funext fun s => (h s).3 v n g a b, fun i g a b => funext fun s => (h s).4 _ (hw s i) g a b⟩

theorem triv_of_inert (hL : IsFld D L) (hχ : C.IsChar L χ) (t : C.Through L χ v) (i : Inert D L v) : Triv L χ v.D := by
  obtain ⟨g, hg, e⟩ := i
  have : C.root v = 1 := eq_one_of_sq D.p_ne_two (C.root_oneUnit t.line) (by
    rw [mul_eq_one_iff_eq_inv, ← C.root_c t.line, ← e, C.root_smul t.line g (hL.reached.le_K hg)])
  exact (Through.mul_iff (C := C) (χ := 1) ⟨t.line, t.unram, fun _ _ _ => rfl, by simp [this]⟩ hL.reached.le_K (.inl hχ)).1 (by rwa [one_mul])

theorem exists_fam (anti : Prop) (h : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w id) (hZ : IsCStablePrimeSet D L Z) (u : ∀ z ∈ Z, C.Unr L χ z)
    (ha : anti → C.Anti L χ) : ∃ (n : ℕ) (S : _) (γ : 𝔾 p → Multiplicative (Fin n → ℤ_[p])) (ρ : _ →* C.Oˣ), Mod D L S ∧ Fam L w S γ ∧
      CharacterDominance.HasSmallValues ρ ∧ (∀ g ∈ L, χ g = ρ (γ g)) ∧ (∀ z ∈ Z, z ∉ S) ∧ (anti → ∀ g ∈ L, γ (D.c * g * D.c⁻¹) = (γ g)⁻¹) := by
  obtain ⟨S₁, s1, lev⟩ := isChar_iff.1 h.twist.1
  obtain ⟨S₂, s2, tor⟩ := h.twist.torus
  have hW := hw.cSet hL
  obtain ⟨F, hF, sub⟩ := CharacterDominance.bdd_level ((s1.union s2.1).union (hW.1.union hZ.1)).finite
  simp only [Set.union_subset_iff] at sub
  obtain ⟨ψ, sm, hψ⟩ := lev.mono le_rfl sub.1.1
  have := Char.zpFinite (L := L) (hF _).1
  obtain ⟨n, q, ρ, sm, hρ⟩ : ∃ (n : ℕ) (q : Cl L.toSubgroup F →ₜ* Multiplicative (Fin n → ℤ_[p])) (ρ : _ →* C.Oˣ), HasSmallOneUnitValues ρ ∧ ∀ x, ρ (q x) = ψ x := by
    obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (Cl L.toSubgroup F ⧸ CommGroup.torsion _)
    let r := QuotientGroup.lift (CommGroup.torsion _) ψ ((toCl_surjective _ F).forall.2 fun g hg => by
      rw [← cl_coe] at hg ⊢; exact (hψ g g.2).trans (tor g g.2 (torsion_map le_rfl sub.1.2 g.2 hg)))
    have sr : HasSmallOneUnitValues r := sm.imp fun _ h => h.imp fun _ h => QuotientGroup.mk_surjective.forall.2 h
    exact ⟨n, ⟨e.toMonoidHom.comp (QuotientGroup.mk' _), e.continuous.comp QuotientGroup.continuous_mk⟩, r.comp e.symm.toMonoidHom,
      sr.comp _, fun x => congrArg r (e.symm_apply_apply x)⟩
  obtain ⟨N, hN⟩ := IsFiniteZpModule.exists_submodule (.id _) ρ.ker sm.isClosed_ker
  have mem : ∀ g ∈ L, χ g = 1 → (fun s => (q (cl _ F g)).toAdd s) ∈ N := fun g a e => (hN _).2 (((hρ _).trans (hψ g a)).trans e)
  obtain ⟨Q, hQ, o, good⟩ := CharacterDominance.exists_aux (σ := Empty) (C := C) (χ := 1) hL nofun (hF _)
  have ic : ∀ v, Inert D L (D.c • v) → Inert D L v := fun v i => PlaceDescent.mem_prime_trans (PlaceDescent.mem_prime_symm i) ⟨_, CharacterDominance.cc hL, mul_smul _ _ _⟩
  have m₀ : Mod D L {v | v ∈ F ∧ ¬ Inert D L v ∧ v ∉ Z} := ⟨⟨⟨fun g hg v ⟨a, b, c⟩ => ⟨(hF ⊤).stable g trivial v a,
    b ∘ PlaceDescent.inert_prime hL (PlaceDescent.mem_prime_symm (PlaceDescent.smul_mem_prime hg v)), fun e => c (by simpa using hZ.stable _ (inv_mem hg) _ e)⟩,
    CharacterDominance.bdd_subset (hF ⊤).finite fun _ e => e.1⟩, fun v ⟨a, b, c⟩ => ⟨(hF ⊤).stable _ trivial v a, b ∘ ic v, c ∘ (CharacterDominance.c_mem_iff hL hZ).1⟩⟩,
    fun _ i e => e.2.1 i⟩
  have m := m₀.union ⟨hQ, fun v i e => not_inert hL.reached.le_K (.inr (good v e).2.2.1) i⟩
  obtain ⟨a, a1, a2⟩ := CharacterDominance.correct N o (hF _).1 m₀.stable hW.stable sub.2.1 (q := fun s g => (q (cl _ F g)).toAdd s)
    (fun s => ⟨fun g a x b => by rw [cl_mul a b, map_mul]; rfl, by
      simp only [cl_coe]; exact (continuous_apply s).comp (continuous_toAdd.comp (q.comp (toCl _ F)).continuous),
      fun v n g a _ => by rw [cl_eq_one_of_mem_I n a, map_one]; rfl, nofun⟩)
    (fun v n g a => mem g a.2 (by_contra fun e => n ⟨by_contra fun n => e (by rw [← hψ g a.2, cl_eq_one_of_mem_I n a.1, map_one]),
      fun i => e (h.twist.unr v i g a.1 a.2), fun z => e (u v z g a.1 a.2)⟩)) (by
      rintro v ⟨_, ⟨i, rfl⟩, e⟩ g a
      exact mem g a.2 (triv_of_inert hL h.twist.1 (PlaceDescent.through_prime h.reg e (h.through i)) (PlaceDescent.inert_prime hL e (hw.conj i)) g a.1 a.2))
  have cg : ∀ {x y}, x - y ∈ N → ρ (.ofAdd x) = ρ (.ofAdd y) := fun e => (ρ.div_mem_ker_iff).1 ((hN _).1 e)
  have e1 : ∀ g ∈ L, χ g = ρ (.ofAdd (a · g)) := fun g hg => ((hρ _).trans (hψ g hg)).symm.trans (cg (a2 g))
  obtain ⟨b, b1, b2⟩ := CharacterDominance.correct_anti N anti hL m.1 hW.cStable a1 fun an g hg => (hN _).2
    ((e1 _ (mul_mem hg (hL.conj_mem g hg))).symm.trans (by rw [h.twist.1.map_mul _ hg _ (hL.conj_mem g hg), ha an g hg, mul_inv_cancel]))
  exact ⟨n, _, _, ρ, m, fam_of_add (fun s => (b1 s).1) fun _ i => PlaceDescent.mem_primesOf (Place.mem_prime_self _ _), smallCh sm,
    fun g hg => (e1 g hg).trans (cg (b2 g hg)), fun z hz e => e.elim (·.2.2 hz) fun e => (good z e).1 (sub.2.2 hz),
    fun an g hg => funext fun s => (b1 s).2 an g hg⟩

theorem exists_unram {σ : Type} [Finite σ] (hL : IsFld D L) (hw : Lines D L w id) (m : Mod D L S) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.Passes L (χ s) w) :
    ∃ (n : ℕ) (Q : _) (β : 𝔾 p → Multiplicative (Fin n → ℤ_[p])), Mod D L Q ∧ Fam L w Q β ∧ (∀ v ∈ Q, v ∉ S ∧ ∀ s, C.Moves L (χ s) v) ∧
      ∀ v ∈ S, ∀ φ, v.IsFrob L φ → ∑ i, (β φ).toAdd i = 1 ∧ β φ ≠ β (D.c * φ * D.c⁻¹) := by
  obtain ⟨F, hF, sub⟩ := CharacterDominance.bdd_level (CharacterDominance.bdd_union m.finite (PlaceDescent.bdd_range w))
  obtain ⟨Q, hQ, o, good⟩ := CharacterDominance.exists_aux hL (fun s => ⟨(h s).twist.1, (h s).reg.nondeg⟩) (hF _)
  obtain ⟨n, x, r⟩ := m.1.1.exists_reps
  choose f f1 f2 using fun i => Place.exists_unramChar L (x i)
  choose a a1 a2 using fun i => CharacterDominance.extend o (sub (.inl (r.mem i))) (f i)
  refine ⟨n, Q, _, ⟨hQ, fun v i e => not_inert hL.reached.le_K (.inr (good v e).2.2.1) i⟩,
    fam_of_add (a := a) (fun i => ⟨(a1 i).1, (a1 i).2, fun v n g b c => ?_, (a1 i).4⟩)
      fun s i => ⟨sub (.inr ⟨i, rfl⟩), fun ⟨g, hg, e⟩ => m.2 _ (hw.conj i) (e ▸ m.stable g hg _ (r.mem s))⟩,
    fun v e => ⟨fun s => (good v e).1 (sub (.inl s)), (good v e).2.2.2⟩, fun v hv φ fr => ?_⟩
  · by_cases e : v ∈ (x i).prime L
    · obtain ⟨y, hy, e⟩ := PlaceDescent.mem_prime_symm e
      have b : y * g * y⁻¹ ∈ (x i).I := e ▸ Place.conj_mem_I_smul.2 b
      rw [← (a1 i).conj hy c, a2 i _ ⟨Place.I_le_D _ b, PlaceDescent.self_conj hy _ c⟩, f1 i _ b]; rfl
    · exact (a1 i).3 v (not_or.2 ⟨e, n⟩) g b c
  obtain ⟨i, e⟩ := r.surj v hv
  have one : a i φ = 1 := by
    obtain ⟨y, hy, e⟩ := PlaceDescent.mem_prime_symm e
    have b : (x i).IsFrob L (y * φ * y⁻¹) := e ▸ fr.smul hy
    rw [← (a1 i).conj hy fr.1, a2 i _ ⟨b.mem_D, b.1⟩, f2 i _ b]; rfl
  refine ⟨(Fintype.sum_eq_single i fun j n => (a1 j).4 v ⟨sub (.inl hv), fun e' => n ?_⟩ _ fr.mem_D fr.1).trans one, fun e' =>
    one_ne_zero (one.symm.trans ((congrFun e' i).trans ((a1 i).4 (D.c • v) ⟨sub (.inl (m.cStable v hv)),
      fun e' => m.2 v (PlaceDescent.mem_prime_trans e' (PlaceDescent.mem_prime_symm e)) hv⟩ _ (Place.conj_mem_D_smul.2 fr.mem_D) (hL.conj_mem _ fr.1))))⟩
  obtain ⟨g, hg, e⟩ := PlaceDescent.mem_prime_trans (PlaceDescent.mem_prime_symm e) e'
  exact r.inj _ _ g hg e

variable (hL : IsFld D L) (hw : Lines D L w id) (s : C.SeesAll L Z w) {f : MvPolynomial (Bool × Finset ι) ℤ}
  (hf : ∀ χ' ψ k, C.Passes L χ' w → C.Anti L χ' → C.Suitable L Z w k ψ → (∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ' v) →
    aeval (C.A L (χ' * ψ) w).uncurry f = 0)
include hL hw s hf

theorem of_family (h : C.Passes L χ w) (h' : C.Passes L χ' w) (ha : C.Anti L χ') (m : Mod D L S) (F : Fam L w S γ) {ρ : T →* C.Oˣ}
    (sm : CharacterDominance.HasSmallValues ρ) (μ : T →ₜ* Multiplicative ℤ_[p]) (eq : ∀ g ∈ L, χ g = χ' g * ρ (γ g)) (mv : ∀ v ∈ S, C.Moves L χ v ∧ C.Moves L χ' v)
    (hI : ∀ z ∈ Z, ∀ g ∈ z.I, g ∈ L → γ g * γ (D.c * g * D.c⁻¹) = 1)
    (hμ : ∀ z ∈ Z, ∀ φ, z.IsFrob L φ → μ (γ φ * γ (D.c * φ * D.c⁻¹)) = .ofAdd 1) : aeval (C.A L χ w).uncurry f = 0 := by
  obtain ⟨R, hR, mem⟩ := CharacterDominance.char_mem h'.twist.1
  obtain ⟨n, hn⟩ := rational h' hw.distinct (F.hom m) F.4 hR mem f
  obtain ⟨j, hj⟩ := sm.ev hR
  refine (hn hj h eq fun v _ => (em' _).imp (F.3 v) fun e => (mv v e).1).2 (eq_zero_of_exact μ hR ?_)
  rintro η ⟨k, pow, ex⟩ j hj
  have fin : ∀ {γ : 𝔾 p → T} {η : T →* C.Oˣ}, Fam L w S γ → (∀ g, η g ^ p ^ (k + 1) = 1) →
      C.Passes L (χ' * fun g => η (γ g)) w ∧ ∀ v ∈ S, C.Moves L (χ' * fun g => η (γ g)) v := fun F pow =>
    have t := F.isTwist m (smallCh (.of_pow pow))
    ⟨(mul_fin h' t (funext fun _ => pow _) (fun i g a b => by simp [F.4 i g a b])
      fun v _ => (em' _).imp (fun n g a b => by simp [F.3 v n g a b]) fun e => (mv v e).2).1,
      fun v e => (h'.reg.isChar'.moves_iff le_rfl ⟨.inl t.1, k + 1, fun g _ => by rw [pow_mul', pow, one_pow]⟩).2 (mv v e).2⟩
  refine (hn hj (fin F pow).1 (fun _ _ => rfl) fun v _ => (em' _).imp (F.3 v) ((fin F pow).2 v)).1 ?_
  obtain ⟨θ, pw, sq⟩ : ∃ θ : T →* C.Oˣ, (∀ g, θ g ^ p ^ (k + 1) = 1) ∧ ∀ g, η g = θ g * θ g := by
    obtain ⟨a, e⟩ := (D.p_odd.pow (n := k + 1)).add_one
    exact ⟨η ^ a, fun g => by rw [MonoidHom.pow_apply, pow_right_comm, pow, one_pow],
      fun g => by rw [MonoidHom.pow_apply, ← pow_add, ← e, pow_succ, pow, one_mul]⟩
  have P := F.sym hL hw m 1
  have N := fin (F.sym hL hw m (-1)) pw
  convert hf _ _ (k + 1) N.1 (fun g hg => ?_) ⟨P.isTwist m (smallCh (.of_pow pw)), fun g hg => ?_, k.succ_pos, funext fun _ => pw _,
    fun i g a b => (congrArg θ (P.4 i g a b)).trans θ.map_one, fun z hz => ⟨fun g a b => by simp [hI z hz g a b], ?_⟩⟩
    fun v _ => (em' _).imp (fun n g a b => (congrArg θ (P.3 v n g a b)).trans θ.map_one) (N.2 v) using 5
  · funext g
    simp only [Pi.mul_apply, sq, mul_assoc (χ' g), ← map_mul, mul_mul_mul_comm (γ g) _ (γ g), zpow_neg, inv_mul_cancel, mul_one]
  · simp only [Pi.mul_apply, F.cc hL hg, ha g hg, zpow_neg_one, mul_inv, ← map_inv, inv_inv, mul_comm (γ g)⁻¹]
  · simp only [F.cc hL hg, zpow_one, mul_comm (γ g)]
  · refine orderOf_eq_prime_pow (fun e => ex _ (hμ z hz _ (mark_isDeep (C := C) hL.reached.le_K (s.line z hz).1 (s.line z hz).2.2).isFrob) ?_) (pw _)
    rw [zpow_one] at e
    rw [sq, mul_pow, e, one_mul]

theorem of_suitable [Nonempty ι] (h : C.Passes L χ w) (u : ∀ z ∈ Z, C.Unr L χ z) : aeval (C.A L χ w).uncurry f = 0 := by
  obtain ⟨_, -, χ', -, h', ha, -⟩ := s.sees (Classical.arbitrary ι) (hw.conj _) false
  replace h' : C.Passes L χ' w := ⟨h'.1, h'.2, fun i => ha.through h'.1 hL (hw.line i) (hw.unram i) (hw.conj i)⟩
  obtain ⟨_, S, γ, ρ, m, F, sm, eq, dj, -⟩ := exists_fam False h hL hw s.cSet u nofun
  obtain ⟨_, S', γ', ρ', m', F', sm', eq', -, an⟩ := exists_fam (Z := ∅) True h' hL hw ⟨isPrimeSet_empty _, nofun⟩ nofun fun _ => ha
  obtain ⟨n, Q, β, mQ, B, hQ, fr⟩ := exists_unram hL hw ((m.union m').union
    ⟨s.cSet, fun v i z => not_inert hL.reached.le_K (.inr (s.line v z).2.1) i⟩) (χ := (cond · χ χ')) (Bool.forall_bool.2 ⟨h', h⟩)
  have N := B.sym hL hw mQ (-1)
  obtain ⟨θ, sθ, ps, mv, sp⟩ := N.exists_mover mQ h hw.distinct fun v e => (hQ v e).2 true
  obtain ⟨θ', sθ', ps', mv', -⟩ := N.exists_mover mQ h' hw.distinct fun v e => (hQ v e).2 false
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[p], t * (2 : ℕ) = 1 := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes hp.out Nat.prime_two).2 D.p_ne_two))).exists_left_inv
  obtain ⟨μ, hμ⟩ : ∃ μ : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ x, μ x = .ofAdd (t * ∑ i, x.toAdd i) :=
    ⟨⟨.mk' (fun x => .ofAdd (t * ∑ i, x.toAdd i)) fun x y => by simp [Finset.sum_add_distrib, mul_add],
      continuous_ofAdd.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_toAdd))⟩, fun _ => rfl⟩
  have cop : ∀ {A B : Type} [CommGroup A] [CommGroup B] {a : A →* C.Oˣ} {b : B →* C.Oˣ}, CharacterDominance.HasSmallValues a → CharacterDominance.HasSmallValues b → CharacterDominance.HasSmallValues (a.coprod b) :=
    fun a b => (a.comp _).mul (b.comp _)
  refine sp f (of_family hL hw s hf ps ps' (fun g hg => ?_) (((m.union m').union mQ).union mQ) (((F.prod F').prod N).prod B)
    (cop (cop (cop sm (sm'.comp invMonoidHom)) (sθ.mul (sθ'.comp invMonoidHom))) CharacterDominance.hasSmallValues_one) (μ.comp (.snd _ _))
    (fun g hg => ?_) (fun v hv => ?_) (fun z hz g a b => ?_) fun z hz φ hφ => ?_)
  · simp only [Pi.mul_apply, B.cc hL hg, ha g hg, zpow_neg_one, mul_inv, ← map_inv, inv_inv, mul_comm (β g)⁻¹]
  · simp only [Pi.mul_apply, eq g hg, eq' g hg, MonoidHom.coprod_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, invMonoidHom_apply,
      map_inv, MonoidHom.one_apply, mul_one]
    rw [mul_mul_mul_comm (ρ' _), mul_inv_cancel_comm_assoc, mul_inv_cancel_comm_assoc]
  · rw [Set.union_assoc, Set.union_self] at hv
    rcases hv with hv | hv
    · obtain ⟨φ, hφ⟩ := Place.exists_isFrob L v
      refine (fun n => ⟨mv v (.inl n), mv' v (.inl n)⟩) fun e => (fr v (.inl hv) φ hφ).2 ?_
      simpa only [zpow_neg_one, mul_inv_eq_one] using e φ hφ.mem_D hφ.1
    · exact ⟨mv v (.inr ((hQ v hv).2 true)), mv' v (.inr ((hQ v hv).2 false))⟩
  · have key : ∀ z ∈ Z, ∀ g ∈ z.I, g ∈ L → γ g = 1 ∧ β g = 1 := fun z hz g a b =>
      ⟨F.3 z (dj z hz) g a b, B.3 z (fun e => (hQ z e).1 (.inr hz)) g a b⟩
    simp [key z hz g a b, key _ (s.cSet.cStable z hz) _ (Place.conj_mem_I_smul.2 a) (hL.conj_mem g b), an trivial g b, B.cc hL b]
  · show μ (β φ * β _) = _
    rw [map_mul, hμ, hμ, (fr z (.inr hz) φ hφ).1, (fr _ (.inr (s.cSet.cStable z hz)) _ (hφ.conj (conj_c_iff hL))).1, ← ofAdd_add]
    exact congrArg _ (by linear_combination ht)

end ArtinSoluble.G.Real
