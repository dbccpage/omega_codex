import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Lines
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.DistinctLeadingPrimes.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.DistinctLeadingPrimes.Directions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.DistinctLeadingPrimes.Independence
noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion Lines MatRep
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W ι : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : K.toSubgroup →* (𝕌 p)ˣ}

variable (t W T U) in
structure Separates (𝒳 : Set (K.toSubgroup →* (𝕌 p)ˣ)) : Prop where
  level : IsLevel K U
  subset : T ⊆ U
  deep : ∀ w ∈ U \ T, w.IsDeep K
  steps : ∀ S ⊆ T, IsLevel K S → (∃ l ∈ V t K S, l ≠ 1) → Steps t K S U
  line : ∃ w ∈ U \ T, ∀ χ ∈ 𝒳, TrivOn χ w.D
  order : ∀ χ ∈ 𝒳, (gm t (xiGerms t W K U χ)).order = nT t U χ
  prime : ∀ χ ∈ 𝒳, Prime (init (gm t (xiGerms t W K U χ)))
  inj : ∀ χ ∈ 𝒳, ∀ ψ ∈ 𝒳, Associated (init (gm t (xiGerms t W K U χ))) (init (gm t (xiGerms t W K U ψ))) → χ = ψ

namespace DistinctLeadingPrimes
variable {𝒳 : Set (K.toSubgroup →* (𝕌 p)ˣ)}

theorem isCh_minimal_level (h : IsCh T χ) : IsCh (pPlaces p ∪ {w ∈ T | ¬ TrivOn χ w.D}) χ :=
  { h with
    level := (isLevel_pPlaces K.toSubgroup).union ⟨fun g hg w hw => ⟨h.level.stable g hg w hw.1, fun t => hw.2 (t.of_mem (mem_prime_comm ⟨g, hg, rfl⟩))⟩,
      h.level.finite.subset (Set.image_mono fun _ h => h.1)⟩
    unr := fun w hw g hg => by_contra fun n => hw (.inr ⟨by_contra fun a => n (h.unr w a g hg), fun t => n (t g (w.I_le_D hg))⟩) }

set_option maxHeartbeats 1600000 in
theorem exists_aux (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (fin : 𝒳.Finite) (ch : ∀ χ ∈ 𝒳, IsCh T χ)
    (lev : ∀ χ ∈ 𝒳, ∀ w ∈ etale t T, TrivOn χ w.D → w.IsDeep K) (hz : z ∈ etale t T) (nz : ∀ χ ∈ 𝒳, ¬ TrivOn χ z.D)
    (g : K.toSubgroup) (hg : eps p g = 1) (hχ : ∀ χ ∈ 𝒳, χ g ≠ 1) : ∃ U, Separates t T U W 𝒳 := by
  obtain ⟨E, hE⟩ := exists_imagQuad ht hK
  classical
  have := fin.to_subtype
  obtain ⟨m, v, hv⟩ := IsPrimeSet.exists_reps (K := K) (S := {w ∈ T | w.IsDeep K.toSubgroup})
    ⟨fun g hg w hw => ⟨hT.stable g hg w hw.1, hw.2.smul hg⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩
  choose Q eQ oQ using fun i => (hv.mem i).2.1.exists_marked K
  obtain rfl : v = fun i => (Q i).w := (funext eQ).symm
  let S := fun χ : 𝒳 => pPlaces p ∪ {w ∈ T | ¬ TrivOn χ.1 w.D}
  let ι := fun χ : 𝒳 => {i // TrivOn χ.1 (Q i).w.D}
  have chS : ∀ χ : 𝒳, IsCh (S χ) χ.1 := fun χ => isCh_minimal_level (ch _ χ.2)
  have ST : ∀ χ, S χ ⊆ T := fun χ => Set.union_subset hT.pPlaces_subset fun _ h => h.1
  obtain ⟨fr⟩ := exists_frame ht hK
  choose b sen using fun χ => fr.exists_isSen (chS χ)
  have point : ∀ (χ : 𝒳) {σ : Type} {Q : σ → Marked p}, IsNew K ∅ Q → (∀ i, TrivOn χ.1 (Q i).w.D) →
      Gal.Point W (ofChar χ.1) (S χ) (etale t (S χ)) z (b χ) Q := fun χ _ Q n tr =>
    have new : IsNew K (S χ) Q := ⟨n.deep, fun i h => h.elim (n.deep i).moving.not_mem_pPlaces (·.2 (tr i)), n.inj⟩
    { toDefect := fr.defect ht hK (chS χ).level ⟨.inr ⟨hz.1, nz _ χ.2⟩, hz.2⟩
      rep := ((chS χ).lined hp hE new tr).rep, new
      indep := indep ht hK (chS χ) (sen χ) fun w h => ⟨.inl (conn_subset h), (·.2 h)⟩
      reg := fun w h => localInv_eq_bot (by
        have : ¬ TrivOn χ.1 w.D := fun a => h.1.elim (lev _ χ.2 w ⟨ST χ h.1, h.2⟩ a).1.not_mem_pPlaces (·.2 a)
        simpa [TrivOn] using this)
      reg' := fun w h => localInv_eq_bot ((ch _ χ.2).tate_ne (.one hT) (conn_subset (t := t) (by_contra fun a => h.2 ⟨h.1, a⟩)))
      line := fun i => by ext; simp [tr i _ (φ_mem_D (n.deep i))] }
  obtain ⟨n, Q', new, cos, gen⟩ := Gal.exists_general_position (A := W) (σ := ι) hp hT (isDeepCoset hT)
    (fun χ : 𝒳 => ofChar χ.1) S (fun χ => etale t (S χ)) (fun _ => z) b (fun _ i => Q i.1)
    (fun χ => Set.union_subset (ST χ) (Set.iUnion_subset fun i => prime_subset hT.stable (hv.mem i.1).1))
    (fun χ => point χ ⟨fun i => ⟨oQ _, (hv.mem _).2⟩, by simp, fun i j g hg e => Subtype.ext (hv.inj _ _ g hg e)⟩ fun i => i.2)
    (by
      rintro (χ | χ)
      · exact sah_testGroup_of_ne_one _ (fun g h _ => by simpa using (ch _ χ.2).eq_one h) (z := g) (by simpa using hχ _ χ.2)
      · obtain ⟨z, -, hz⟩ := (ch _ χ.2).tate_ne (W := W) (.one hT) E.v_mem
        exact sah_testGroup_of_ne_one _ (fun g h e => by simp [tate_ofChar, (ch _ χ.2).eq_one h, epsChar_eq_one e]) hz)
    (distinct (by
      rintro (χ | χ) (ψ | ψ) e
      · congr 1; ext g; simpa using e g
      · obtain ⟨z, -, hz⟩ := (ch _ ψ.2).tate_ne (W := W) (ch _ χ.2) E.v_mem
        exact absurd (by simpa using (e z).symm) hz
      · obtain ⟨z, -, hz⟩ := (ch _ χ.2).tate_ne (W := W) (ch _ ψ.2) E.v_mem
        exact absurd (by simpa using e z) hz
      · congr 1; ext g; simpa [tate_ofChar, div_eq_mul_inv] using e g))
  have t' : ∀ χ ∈ 𝒳, ∀ j, TrivOn χ (Q' j).w.D := fun χ h j => ((ch _ h).trivOn_iff (new.not_mem j)
    (by rw [coe_φ (new.deep j)]; exact (new.deep j).isFrob)).2 ((ch _ h).eq_one (toCl_test (cos j)))
  have hT1 := hT.union (isPrimeSet_primes K.toSubgroup Q')
  obtain ⟨A, Aχ, oA, ⟨g', hg', eg'⟩, see⟩ := exists_open hp ht hK hT (O := ⋂ χ ∈ 𝒳, {x | χ x ≠ 1})
    (fin.isOpen_biInter fun χ h => (ch _ h).isLocallyConstant {1}ᶜ) ⟨g, Set.mem_iInter₂.2 hχ, hg⟩
  obtain ⟨Q₁, aux, deep1, onto⟩ := Aux.exists_onto_rat hp (E.complex.mono hE) hT1 (𝒜 := Subtype.val '' A)
    (K.isOpen.isOpenMap_subtype_val _ oA) ⟨g', ⟨g', hg', rfl⟩, g'.2, eg'⟩
  have frob : ∀ w ∈ Q₁, ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ (∃ a ∈ A, ∀ S ⊆ T, toCl _ S φ = toCl _ S a) ∧ ∀ χ ∈ 𝒳, χ φ ≠ 1 := fun w hw => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨_, ⟨a, ha, rfl⟩, -, e⟩ := aux.cl_frob hw hφ
    replace e := fun S (h : S ⊆ T) => e S (h.trans Set.subset_union_left)
    simp only [cl_coe, cl_of_mem hφ.mem] at e
    exact ⟨⟨φ, hφ.mem⟩, hφ, ⟨a, ha, e⟩, fun χ h => (ch _ h).congr (e T le_rfl) ▸ Set.mem_iInter₂.1 (Aχ ha) χ h⟩
  have hU := hT1.union aux.primeSet
  let U := T ∪ primes K Q' ∪ Q₁
  have TU : T ⊆ U := fun _ h => .inl (.inl h)
  have all : IsNew K ∅ (Sum.elim Q Q') := ⟨by rintro (i | i); exacts [⟨oQ _, (hv.mem _).2⟩, new.deep i], by simp, by
    rintro (i | i) (j | j) g hg e
    · exact congrArg _ (hv.inj i j g hg e)
    · exact absurd (e ▸ hT.stable g hg _ (hv.mem i).1 : (Sum.elim Q Q' (.inr j)).w ∈ T) (new.not_mem j)
    · exact absurd ((hT.stable.smul_mem_iff hg).1 (e ▸ (hv.mem j).1 : g • (Sum.elim Q Q' (.inr i)).w ∈ T)) (new.not_mem i)
    · exact congrArg _ (new.inj i j g hg e)⟩
  have mem : ∀ i, (Sum.elim Q Q' i).w ∈ T ∪ primes K Q' := by rintro (i | i); exacts [.inl (hv.mem i).1, .inr (new.isReps.mem i)]
  let q := fun χ : 𝒳 => Sum.elim (fun i : ι χ => Q i.1) Q'
  let em := fun χ : 𝒳 => ((Function.Embedding.subtype _ : ι χ ↪ _).sumMap (.refl (Fin (n + 1))))
  have eq : ∀ χ, q χ = Sum.elim Q Q' ∘ em χ := fun χ => funext (by rintro (i | i) <;> rfl)
  have tr : ∀ (χ : 𝒳) i, TrivOn χ.1 (q χ i).w.D := by rintro χ (i | i); exacts [i.2, t' _ χ.2 i]
  have pq := fun χ => point χ (Q := q χ) (eq χ ▸ all.comp _) (tr χ)
  have nq := fun χ => (pq χ).new
  have ex : ∀ χ : 𝒳, ∃ Δ : (Fin fr.n ⊕ ι χ ⊕ Fin (n + 1) → 𝔾 p) → 𝕌 p,
      Gal.IsGal W (ofChar χ.1) (S χ ∪ primes K (q χ)) (etale t (S χ)) z Δ := fun χ =>
    (Gal.exists_plucker hp (pq χ).toDefect ((pq χ).rep.mono Set.subset_union_left) (nq χ)).imp fun _ h =>
      h.2 _ (.id W (𝕌 p)) fun i => by simp [tr χ i _ (τ_mem_D ((nq χ).deep i)), tr χ i _ (φ_mem_D ((nq χ).deep i))]
  choose Δ₀ h₀ using ex
  obtain ⟨irr, sep⟩ := gen Δ₀ h₀
  clear gen
  let co : 𝔾 p → PolyFn.additive (𝕌 p) (V t K U) := fun g =>
    ⟨fun l => (coord p W (𝕌 p) (toCl K.toSubgroup U (inK _ g))).1 l.1, fun a b => (coord p W (𝕌 p) (toCl K.toSubgroup U (inK _ g))).2 a.1 b.1⟩
  have dirs : ∀ x y : Marked p → ℕ, ∃ c ≠ (0 : (𝕌 p)), ∃ l : V t K U, ∀ χ i,
      (coord p W (𝕌 p) (toCl K.toSubgroup U (inK _ (q χ i).τ))).1 l.1 = c * x (q χ i) ∧
      -(coord p W (𝕌 p) (toCl K.toSubgroup U (inK _ (q χ i).φ))).1 l.1 = c * y (q χ i) := fun x y => by
    choose f f1 f2 _ using fun i => (all.deep i).exists_coords
    obtain ⟨j, hj⟩ : ∃ j : Marked p → Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ q a, (j q (.ofAdd a)).toAdd = x q * a.1 - y q * a.2 :=
      ⟨fun q => ⟨(AddMonoidHom.mk' (fun a : ℤ_[p] × ℤ_[p] => x q * a.1 - y q * a.2) fun a b => by simp; ring).toMultiplicative,
        show Continuous fun a : ℤ_[p] × ℤ_[p] => x q * a.1 - y q * a.2 by fun_prop⟩, fun _ _ => rfl⟩
    obtain ⟨c, hc, l, hl, e⟩ := exists_dir (t := t) (U := U) onto Set.subset_union_right _ mem hT1
      (fun i => (all.deep i).moving.not_mem_pPlaces) all.inj (fun i => (j (Sum.elim Q Q' i)).comp (f i))
      fun i => .inl (prime_subset hU.stable (.inl (mem i)))
    refine ⟨_, padic_ne_zero W (𝕌 p) hc, ⟨l, hl⟩, fun χ i => ?_⟩
    rw [eq, Function.comp_apply]; generalize em χ i = i
    simp only [coord, e i _ (τ_mem_D (all.deep i)), e i _ (φ_mem_D (all.deep i)), ContinuousMonoidHom.comp_toFun]
    rw [f1 i _ (coe_τ (all.deep i)), f2 i _ (coe_φ (all.deep i)), hj, hj]; simp
  let Δ := fun χ : 𝒳 => restrictedForm t K U W (q χ) (Gal.num (Δ₀ χ) (b χ) (q χ))
  have pr : ∀ χ, Prime (Δ χ) := fun χ => by
    have inj : Function.Injective (q χ) := fun i j e => (nq χ).inj i j 1 (one_mem _) (by simp [e])
    convert PolyFn.prime_aeval (x := Sum.elim (fun i => co (q χ i).τ)
      fun i => -co (q χ i).φ) (Fintype.linearIndependent_iff.2 fun a ha k => ?_) (irr χ) using 1
    · rw [← AlgHom.coe_toRingHom, map_form]
      simp only [AlgHom.coe_toRingHom, Function.comp_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact map_form (PolyFn.pull (𝕌 p) (V t K U).subtype).toRingHom _ _ _
    obtain ⟨c, hc, l, e⟩ := dirs (Function.extend (q χ) (fun i => if .inl i = k then 1 else 0) 0)
      (Function.extend (q χ) (fun i => if .inr i = k then 1 else 0) 0)
    have := congrArg (fun f : PolyFn.additive (𝕌 p) _ => f.1 l) ha
    simp only [Submodule.coe_sum, Finset.sum_apply] at this
    rw [Finset.sum_congr rfl (g := fun i => a i * (c * (if i = k then 1 else 0 : ℕ))) (by
      rintro (i | i) -
      exacts [congrArg (a _ * ·) ((e χ i).1.trans (by rw [inj.extend_apply])), congrArg (a _ * ·) ((e χ i).2.trans (by rw [inj.extend_apply]))])] at this
    rw [Fintype.sum_eq_single k fun i hi => by rw [if_neg hi]; simp] at this
    simpa [hc] using this
  have ld : ∀ χ : 𝒳, (gm t (xiGerms t W K U χ.1)).order = nT t U χ.1 ∧ Associated (init (gm t (xiGerms t W K U χ.1))) (Δ χ) := fun χ => by
    obtain ⟨d, -, h, a⟩ := lead_xiGerms (W := W) hp ht hK (chS χ) (sen χ) (pq χ) hU
      (Set.union_subset ((ST χ).trans TU) (Set.iUnion_subset fun i => prime_subset hU.stable (.inl (by rw [eq]; exact mem _)))) (tr χ) (by
        rintro w ⟨(h | h) | h, nc⟩ tw
        · obtain ⟨i, hi⟩ := hv.surj w ⟨h, lev _ χ.2 w ⟨h, nc⟩ tw⟩
          exact Set.mem_iUnion.2 ⟨.inl ⟨i, tw.of_mem (mem_prime_comm hi)⟩, hi⟩
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
          exact Set.mem_iUnion.2 ⟨.inr i, hi⟩
        · obtain ⟨φ, hφ, -, k⟩ := frob w h
          exact absurd (tw φ hφ.mem_D) (k _ χ.2)) (h₀ χ)
    have d0 := a.ne_zero_iff.2 (pr χ).ne_zero
    exact ⟨order_of_lead h d0, (Associated.of_eq (init_of_lead h d0)).trans a⟩
  refine ⟨U, hU, TU, ?_, fun S le hS dir => steps_of_reach hS hU (le.trans TU) fun Y hY k lt => ?_,
    ⟨_, ⟨.inl (mem (.inr 0)), new.not_mem 0⟩, fun χ h => t' χ h 0⟩, fun χ h => (ld ⟨χ, h⟩).1,
    fun χ h => (ld ⟨χ, h⟩).2.symm.prime (pr _), fun χ h ψ k a => ?_⟩
  · rintro w ⟨(h | h) | h, k⟩
    · exact absurd h k
    · obtain ⟨i, g, rfl⟩ := mem_primes.1 h; exact (new.deep i).deep.smul g.2
    · exact deep1 w h
  · by_cases c : Q₁ ⊆ Y
    · obtain ⟨w, a, b⟩ := Set.exists_of_ssubset lt
      obtain ⟨φ, hφ⟩ := w.exists_isFrob K
      obtain ⟨f, f1, f2⟩ := w.exists_unramChar K
      obtain ⟨c, hc, l, hl, e⟩ := exists_dir (t := t) onto c (fun _ : Unit => w) (fun _ => a.resolve_right fun h => b (c h))
        hT1 (fun _ h => b (hY.pPlaces_subset h)) (by simp) (fun _ => f) fun _ => .inr f1
      refine ⟨w, ⟨a, b⟩, ⟨φ, hφ.mem⟩, l, hl, hφ, fun h => hc ?_⟩
      have := e () ⟨φ, hφ.mem⟩ hφ.mem_D
      rw [h, f2 _ hφ] at this; simpa using this.symm
    · obtain ⟨w, a, b⟩ := Set.not_subset.1 c
      obtain ⟨φ, hφ, ⟨x, hx, e⟩, -⟩ := frob w a
      obtain ⟨l, hl, h⟩ := see S ⟨le, hS⟩ dir x hx
      exact ⟨w, ⟨.inr a, b⟩, φ, l.comp (Cl.map le_rfl k), fun w a g b => by simpa using hl w a g b, hφ, by simpa [← e S le] using h⟩
  obtain ⟨u, hu⟩ := (ld ⟨ψ, k⟩).2.symm.trans (a.symm.trans (ld ⟨χ, h⟩).2)
  obtain ⟨r, -, hr⟩ := PolyFn.eq_of_isUnit u.isUnit
  have ev : ∀ l, PolyFn.ev l (Δ ⟨χ, h⟩) = r * PolyFn.ev l (Δ ⟨ψ, k⟩) := fun l => by
    rw [← hu, map_mul, hr, AlgHom.commutes, mul_comm]; rfl
  have deg : Fintype.card (ι ⟨χ, h⟩ ⊕ Fin (n + 1)) = Fintype.card (ι ⟨ψ, k⟩ ⊕ Fin (n + 1)) := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt PolyFn.ext (pr ⟨χ, h⟩).ne_zero)
    have := ev (l * l)
    rw [ev_mul_self_restrictedForm, ev_mul_self_restrictedForm, mul_left_comm, ← ev] at this
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast mul_right_cancel₀ hl this)
  refine congrArg Subtype.val (sep ⟨χ, h⟩ ⟨ψ, k⟩ r fun x y => ?_)
  obtain ⟨c, hc, l, e⟩ := dirs x y
  have := ev l
  simp only [Δ, PolyFn.ev_pull, Subgroup.coe_subtype, ev_formFn, e, form_smul] at this
  rw [deg, mul_left_comm] at this
  exact mul_left_cancel₀ (pow_ne_zero _ hc) this

theorem main (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (fin : 𝒳.Finite) (lev : ∀ χ ∈ 𝒳, Mix.Lev t T χ)
    (g : K.toSubgroup) (e : eps p g = 1) (ne : ∀ χ ∈ 𝒳, χ g ≠ 1) : ∃ U, Separates t T U W 𝒳 := by
  have := fin.to_subtype
  obtain ⟨q, hq, -, -, new, -, he, -, hM⟩ := chebotarev hT.toIsPrimeSet g.2 (Set.countable_range fun χ : 𝒳 =>
    (⟨χ.1.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ ((lev _ χ.2).isLocallyConstant {1})⟩ : LimitField p))
  have deep : ∀ w ∈ q.w.prime K, w.IsDeep K := by
    rintro _ ⟨a, ha, rfl⟩; exact ((hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (he.trans e)).smul ha
  have h1 := hT.union (q.w.isPrimeSet_prime _)
  obtain ⟨U, s⟩ := exists_aux (W := W) (z := q.w) hp ht hK h1 fin (fun χ h => (lev χ h).toIsCh.mono h1 Set.subset_union_left)
    (fun χ h w a tr => a.1.elim (fun b => (lev χ h).deep w ⟨b, a.2⟩ tr) (deep w))
    ⟨.inr (q.w.mem_prime_self _), fun h => hq.moving.not_mem_pPlaces (conn_subset h)⟩ (fun χ h tr => by
      obtain ⟨x, (hx : χ x = 1), (ex : x.1 = _)⟩ := (hM _ ⟨⟨χ, h⟩, rfl⟩).2
      exact ne χ h (by simpa [hx] using tr (g * x) (by simpa [ex] using hq.isFrob.mem_D))) g e ne
  exact ⟨U, s.level, fun _ h => s.subset (.inl h), fun w h => (em _).elim (deep w) fun k => s.deep w ⟨h.1, (·.elim h.2 k)⟩,
    fun S h => s.steps S (h.trans Set.subset_union_left), s.line.imp fun _ h => ⟨⟨h.1.1, mt .inl h.1.2⟩, h.2⟩, s.order, s.prime, s.inj⟩

end DistinctLeadingPrimes
end ArtinSoluble.C.Mix
