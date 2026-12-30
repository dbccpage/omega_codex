import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Germ
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.GeneralPosition

noncomputable section
namespace ArtinSoluble.C
open Iwasawa Expansion System MatRep Lines

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] {χ ψ : K.toSubgroup →* κˣ}

theorem exists_eps (K : LimitField p) (hw : w ∈ pPlaces p) : ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ∀ n ≠ 0, (eps p g : ℤ_[p]) ^ n ≠ 1 := by
  have hu : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg, e⟩ := exists_mem_I_eps_eq hw hu.unit
  obtain ⟨m, hm, -, h⟩ := K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  refine ⟨⟨_, h⟩, pow_mem (w.I_le_D hg) m, fun n hn k => ?_⟩
  have : ((p + 1) ^ m) ^ n = 1 := Nat.cast_injective (R := ℤ_[p]) (by simpa [e] using k)
  simp [hn, hm.ne', (Fact.out : p.Prime).ne_zero] at this

theorem exists_dir {Q U : Set (Place p)} (h : Aux.Onto K ℚ_[p] T Q) (hU : Q ⊆ U) (v : ι → Place p) (hv : ∀ i, v i ∈ T)
    (inj : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p])
    (hf : ∀ i, (v i).prime K ⊆ U ∨ ∀ x : ↥((v i).D ⊓ K), ↑x ∈ (v i).I → f i x = 1) :
    ∃ c ≠ 0, ∃ l : Dir p (Cl K.toSubgroup U), ∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D),
      (l (toCl _ U x)).toAdd = c * (f i ⟨x, hx, x.2⟩).toAdd := by
  let j : Multiplicative ℤ_[p] →ₜ* Multiplicative ℚ_[p] :=
    ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩
  obtain ⟨F, h1, h2, h3⟩ := h v hv inj fun i => j.comp (f i)
  have cF := continuous_toAdd.comp F.continuous
  obtain ⟨M, M0, hM⟩ := (isCompact_range cF).isBounded.exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 M0) (Padic.norm_p_lt_one (p := p))
  have hb : ∀ g, ‖(p : ℚ_[p]) ^ n * (F g).toAdd‖ ≤ 1 := fun g => by
    rw [norm_mul, norm_pow, ← inv_mul_cancel₀ M0.ne']
    exact mul_le_mul hn.le (hM _ ⟨g, rfl⟩) (norm_nonneg _) (by positivity)
  obtain ⟨F', hF'⟩ : ∃ F' : K.toSubgroup →ₜ* Multiplicative ℤ_[p], ∀ g, (((F' g).toAdd : ℤ_[p]) : ℚ_[p]) = p ^ n * (F g).toAdd :=
    ⟨⟨.mk' (fun g => .ofAdd (α := ℤ_[p]) ⟨_, hb g⟩) fun a b => Subtype.ext (show (p : ℚ_[p]) ^ n * (F (a * b)).toAdd =
      p ^ n * (F a).toAdd + p ^ n * (F b).toAdd by simp [mul_add]), (continuous_const.mul cF).subtype_mk hb⟩, fun _ => rfl⟩
  obtain ⟨l, hl⟩ := Aux.exists_cl (S := U) F' fun w hw x hx => Multiplicative.toAdd.injective <| PadicInt.ext <| by
    suffices F x = 1 by simp [hF', this]
    by_cases a : w ∈ T
    · by_cases! b : ∀ i, w ∉ (v i).prime K
      · exact h2 w a b x (w.I_le_D hx)
      obtain ⟨i, b⟩ := b
      have u := (hf i).resolve_left fun k => hw (k b)
      obtain ⟨g, hg, rfl⟩ := b
      have hI := Place.mem_I_smul.1 hx
      simpa using (h1 i ((⟨g, hg⟩ : K.toSubgroup)⁻¹ * x * ⟨g, hg⟩) (Place.I_le_D _ hI)).trans (congrArg j (u _ hI))
    · exact h3 w (fun k => k.elim a fun k => hw (hU k)) x hx
  refine ⟨p ^ n, by simp [(Fact.out : p.Prime).ne_zero], l, fun i x hx => PadicInt.ext ?_⟩
  rw [← cl_coe, hl _ x.2, hF', h1 i _ hx]; rfl

variable [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [CharZero κ]

theorem IsCh.tate_ne (h : IsCh T χ) (k : IsCh T ψ) (hw : w ∈ pPlaces p) :
    ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ (ofChar χ).tate W g () () ≠ ψ g := by
  obtain ⟨g, hg, ho⟩ := exists_eps K hw
  obtain ⟨n, hn⟩ := (k.mul h).pow_eq
  refine ⟨g, hg, fun e => ho (p ^ n) (by simp [(Fact.out : p.Prime).ne_zero]) (padic_injective ((algebraMap W κ).comp (algebraMap _ W)) ?_)⟩
  rw [tate_ofChar, epsChar_eq (PComplete.mem_maximalIdeal p W) (algebraMap _ W), div_eq_iff (by simp)] at e
  simpa [e] using congrArg Units.val (DFunLike.congr_fun hn g)

variable (W E) in
structure Separates (𝒳 : Set (K.toSubgroup →* κˣ)) (T : Set (Place p)) : Prop where
  level : IsLevel K T
  line : ∃ w ∈ T, w ∉ pPlaces p ∧ ∀ χ ∈ 𝒳, TrivOn χ w.D
  prime : ∀ χ ∈ 𝒳, Prime (init (germ (xi W E K) T χ))
  order : ∀ χ ∈ 𝒳, (germ (xi W E K) T χ).order = nTriv E T χ
  inj : ∀ χ ∈ 𝒳, ∀ ψ ∈ 𝒳, Associated (init (germ (xi W E K) T χ)) (init (germ (xi W E K) T ψ)) → χ = ψ

variable (W) in
def formFn [Fintype ι] [DecidableEq ι] (K : LimitField p) (T : Set (Place p)) (Q : ι → Marked p) (D : Finset ι → κ) :
    PolyFn κ (Dir p (Cl K.toSubgroup T)) :=
  form (fun J => algebraMap κ _ (D J)) (fun i => PolyFn.lin (coord p W κ (toCl _ T (inK _ (Q i).τ))))
    fun i => -PolyFn.lin (coord p W κ (toCl _ T (inK _ (Q i).φ)))

theorem ev_formFn [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) (D : Finset ι → κ) (l) : PolyFn.ev l (formFn W K T Q D) =
    form D (fun i => (coord p W κ (toCl _ T (inK _ (Q i).τ))).1 l) fun i => -(coord p W κ (toCl _ T (inK _ (Q i).φ))).1 l :=
  map_form (PolyFn.ev l).toRingHom _ _ _

theorem lead_germ_xi [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} (hp : p ≠ 2) (h : IsCh S χ)
    (hl : (ofChar χ).Lined W E S (S \ E.P) Q 1) (hT : IsLevel K T) (k : S ∪ primes K Q ⊆ T)
    (t : ∀ i, TrivOn χ (Q i).w.D) (un : ∀ w ∈ T, TrivOn χ w.D → w ∈ primes K Q) :
    ∃ d, nTriv E T χ = Fintype.card ι ∧ Lead (nTriv E T χ) (germ (xi W E K) T χ) d ∧
      Associated d (formFn W K T Q fun J => (ofChar χ).galVec W S (S \ E.P) Q 1 (Charts.sel J)) := by
  have := zpFinite hT
  have h' := h.mono hT (Set.subset_union_left.trans k)
  obtain ⟨u, hu, c, e, hc⟩ := xi_expansion' hp hl hT k (fun w hw => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    exact ⟨⟨φ, hφ.mem⟩, hφ, fun e => hw.2 (.inr (un w hw.1 ((h.trivOn_iff (fun a => hw.2 (.inl a)) (φ := ⟨φ, hφ.mem⟩) hφ).2 e)))⟩) _ h'.pt_of
  have n : nTriv E T χ = Fintype.card ι := nPrimes_eq (u := fun i => (Q i).w)
    ⟨fun i => ⟨⟨k (.inr (hl.new.isReps.mem i)), fun a => (hl.new.deep i).moving.not_mem_pPlaces (E.P_subset a)⟩, t i⟩,
      fun w hw => hl.new.isReps.surj w (un w hw.1.1 hw.2), hl.new.inj⟩
  refine ⟨_, n, h'.smooth.lead_tay.2 fun l => ?_, associated_unit_mul_left _ _ (hu.isUnit.map (algebraMap κ _))⟩
  have := lead_lineForm (Q := Q) hT (pt W T χ) (fun i => by simp [h'.pt_of, t i _ (τ_mem_D (hl.new.deep i))])
    (fun i => by simp [h'.pt_of, t i _ (φ_mem_D (hl.new.deep i))]) c l
  simp only [hc] at this
  rw [n, e, map_mul, ev_formFn, mul_form]; exact this

theorem IsCh.lined (hp : p ≠ 2) (hK : K ≤ E.E) (h : IsCh S χ) {Q : ι → Marked p} (hQ : IsNew K S Q) (t : ∀ i, TrivOn χ (Q i).w.D) :
    (ofChar χ).Lined W E S (S \ E.P) Q 1 where
  odd := hp
  bal := .xi hK h.level
  rep := .ofChar (PComplete.mem_maximalIdeal p W) (.of_isLocallyConstant (h.isLocallyConstant.comp _)) fun g ⟨w, hw, hg⟩ => h.unr w hw g hg
  new := hQ
  line i := by simpa [t i _ (φ_mem_D (hQ.deep i))] using isLineMat_one 1 (ofChar χ (inK _ (Q i).φ))

variable {𝒳 : Set (K.toSubgroup →* κˣ)}

set_option maxHeartbeats 800000 in
theorem exists_separates_aux (hp : p ≠ 2) (hK : K ≤ E.E) (hT : IsLevel K T) (fin : 𝒳.Finite) (ch : ∀ χ ∈ 𝒳, IsCh T χ)
    (lev : ∀ χ ∈ 𝒳, ∀ w ∈ T, TrivOn χ w.D → w.IsDeep K) (l₀ : Dir p (Cl K.toSubgroup T)) (g : K.toSubgroup)
    (hg : eps p g = 1) (hχ : ∀ χ ∈ 𝒳, χ g ≠ 1) (hl : l₀ (toCl _ T g) ≠ 1) :
    ∃ U, T ⊆ U ∧ (∀ w ∈ U \ T, w.IsDeep K) ∧ Chain K.toSubgroup T U ∧ Separates E W 𝒳 U := by
  classical
  have := fin.to_subtype
  obtain ⟨m, v, hv⟩ := IsPrimeSet.exists_reps (K := K) (S := {w ∈ T | w.IsDeep K.toSubgroup})
    ⟨fun g hg w hw => ⟨hT.stable g hg w hw.1, hw.2.smul hg⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩
  choose Q eQ oQ using fun i => (hv.mem i).2.1.exists_marked K
  obtain rfl : v = fun i => (Q i).w := (funext eQ).symm
  let S := fun χ : 𝒳 => {w ∈ T | ¬ TrivOn χ.1 w.D}
  let ι := fun χ : 𝒳 => {i // TrivOn χ.1 (Q i).w.D}
  have chS : ∀ χ : 𝒳, IsCh (S χ) χ.1 := fun χ =>
    (ch _ χ.2).min fun w hw t => (lev _ χ.2 w (hT.pPlaces_subset hw) t).1.not_mem_pPlaces hw
  obtain ⟨n, Q', new, cos, irr, sep⟩ := exists_general_position (A := W) (E := E) (ι := ι) hp hT (isDeepCoset hT)
    (fun χ : 𝒳 => ofChar χ.1) S (fun _ i => Q i.1)
    (fun χ => Set.union_subset (fun _ h => h.1) (Set.iUnion_subset fun i => prime_subset hT.stable (hv.mem i.1).1))
    (fun χ => (chS χ).lined hp hK ⟨fun i => ⟨oQ _, (hv.mem _).2⟩, fun i h => h.2 i.2, fun i j g hg e => Subtype.ext (hv.inj _ _ g hg e)⟩ fun i => i.2)
    (fun χ w hw => localInv_eq_bot (by simpa [TrivOn] using hw.1.2))
    (fun χ w hw => localInv_eq_bot ((ch _ χ.2).tate_ne (.one hT) (E.P_subset hw)))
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
  obtain ⟨Q₁, aux, deep1, onto⟩ := Aux.exists_onto_rat hp (E.complex.mono hK) hT1
    (𝒜 := Subtype.val '' ({x : K.toSubgroup | l₀ (toCl _ T x) ≠ 1} ∩ ⋂ χ ∈ 𝒳, {x | χ x ≠ 1}))
    (K.isOpen.isOpenMap_subtype_val _ ((isOpen_ne.preimage (l₀.comp (toCl _ T)).continuous).inter
      (fin.isOpen_biInter fun χ h => (ch _ h).isLocallyConstant {1}ᶜ))) ⟨g, ⟨g, ⟨hl, Set.mem_iInter₂.2 hχ⟩, rfl⟩, g.2, hg⟩
  have frob : ∀ w ∈ Q₁, ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ l₀ (toCl _ T φ) ≠ 1 ∧ ∀ χ ∈ 𝒳, χ φ ≠ 1 := fun w hw => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨_, ⟨a, ha, rfl⟩, -, e⟩ := aux.cl_frob hw hφ
    replace e := e T Set.subset_union_left
    rw [cl_coe, cl_of_mem hφ.mem] at e
    exact ⟨⟨φ, hφ.mem⟩, hφ, e ▸ ha.1, fun χ h => (ch _ h).congr e ▸ Set.mem_iInter₂.1 ha.2 χ h⟩
  have hU := hT1.union aux.primeSet
  let U := T ∪ primes K Q' ∪ Q₁
  have TU : T ⊆ U := fun _ h => .inl (.inl h)
  refine ⟨U, TU, ?_, .of_reach hT hU TU fun V hV k lt => ?_, ?_⟩
  · rintro w ⟨(h | h) | h, k⟩
    · exact absurd h k
    · obtain ⟨i, g, rfl⟩ := mem_primes.1 h; exact (new.deep i).deep.smul g.2
    · exact deep1 w h
  · by_cases c : Q₁ ⊆ V
    · obtain ⟨w, a, b⟩ := Set.exists_of_ssubset lt
      obtain ⟨φ, hφ⟩ := w.exists_isFrob K
      obtain ⟨f, f1, f2⟩ := w.exists_unramChar K
      obtain ⟨c, hc, l, e⟩ := exists_dir onto c (fun _ : Unit => w) (fun _ => a.resolve_right fun h => b (c h)) (by simp) (fun _ => f) fun _ => .inr f1
      refine ⟨w, ⟨a, b⟩, ⟨φ, hφ.mem⟩, l, hφ, fun h => hc ?_⟩
      have := e () ⟨φ, hφ.mem⟩ hφ.mem_D
      rw [h, f2 _ hφ] at this; simpa using this.symm
    · obtain ⟨w, a, b⟩ := Set.not_subset.1 c
      obtain ⟨φ, hφ, h, -⟩ := frob w a
      exact ⟨w, ⟨.inr a, b⟩, φ, l₀.comp (Cl.map le_rfl k), hφ, by simpa using h⟩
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
  have t : ∀ (χ : 𝒳) i, TrivOn χ.1 (q χ i).w.D := by rintro χ (i | i); exacts [i.2, t' _ χ.2 i]
  have nq : ∀ χ, IsNew K (S χ) (q χ) := fun χ =>
    have : IsNew K ∅ (q χ) := eq χ ▸ all.comp _
    ⟨this.deep, fun i h => h.2 (t χ i), this.inj⟩
  have dirs : ∀ x y : Marked p → ℕ, ∃ c ≠ (0 : κ), ∃ l, ∀ χ i,
      (coord p W κ (toCl K.toSubgroup U (inK _ (q χ i).τ))).1 l = c * x (q χ i) ∧
      -(coord p W κ (toCl K.toSubgroup U (inK _ (q χ i).φ))).1 l = c * y (q χ i) := fun x y => by
    choose f f1 f2 _ using fun i => (all.deep i).exists_coords
    obtain ⟨j, hj⟩ : ∃ j : Marked p → Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ q a, (j q (.ofAdd a)).toAdd = x q * a.1 - y q * a.2 :=
      ⟨fun q => ⟨(AddMonoidHom.mk' (fun a : ℤ_[p] × ℤ_[p] => x q * a.1 - y q * a.2) fun a b => by simp; ring).toMultiplicative,
        show Continuous fun a : ℤ_[p] × ℤ_[p] => x q * a.1 - y q * a.2 by fun_prop⟩, fun _ _ => rfl⟩
    obtain ⟨c, hc, l, e⟩ := exists_dir (U := U) onto Set.subset_union_right _ mem all.inj (fun i => (j (Sum.elim Q Q' i)).comp (f i))
      fun i => .inl (prime_subset hU.stable (.inl (mem i)))
    refine ⟨_, padic_ne_zero W κ hc, l, fun χ i => ?_⟩
    rw [eq, Function.comp_apply]; generalize em χ i = i
    simp only [coord, e i _ (τ_mem_D (all.deep i)), e i _ (φ_mem_D (all.deep i)), ContinuousMonoidHom.comp_toFun]
    rw [f1 i _ (coe_τ (all.deep i)), f2 i _ (coe_φ (all.deep i)), hj, hj]; simp
  let Δ := fun χ : 𝒳 => formFn W K U (q χ) fun J => (ofChar χ.1).galVec W (S χ) (S χ \ E.P) (q χ) 1 (Charts.sel J)
  have pr : ∀ χ, Prime (Δ χ) := fun χ => by
    have inj : Function.Injective (q χ) := fun i j e => (nq χ).inj i j 1 (one_mem _) (by simp [e])
    convert PolyFn.prime_aeval (x := Sum.elim (fun i => coord p W κ (toCl K.toSubgroup U (inK _ (q χ i).τ)))
      fun i => -coord p W κ (toCl K.toSubgroup U (inK _ (q χ i).φ))) (Fintype.linearIndependent_iff.2 fun a ha k => ?_) (irr χ) using 1
    · rw [← AlgHom.coe_toRingHom, map_form]
      simp only [AlgHom.coe_toRingHom, Function.comp_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X]; rfl
    obtain ⟨c, hc, l, e⟩ := dirs (Function.extend (q χ) (fun i => if .inl i = k then 1 else 0) 0)
      (Function.extend (q χ) (fun i => if .inr i = k then 1 else 0) 0)
    have := congrArg (fun f : PolyFn.additive κ _ => f.1 l) ha
    simp only [Submodule.coe_sum, Finset.sum_apply] at this
    rw [Finset.sum_congr rfl (g := fun i => a i * (c * (if i = k then 1 else 0 : ℕ))) (by
      rintro (i | i) -
      exacts [congrArg (a _ * ·) ((e χ i).1.trans (by rw [inj.extend_apply])), congrArg (a _ * ·) ((e χ i).2.trans (by rw [inj.extend_apply]))])] at this
    rw [Fintype.sum_eq_single k fun i hi => by rw [if_neg hi]; simp] at this
    simpa [hc] using this
  have ld : ∀ χ : 𝒳, ((germ (xi W E K) U χ.1).order = nTriv E U χ.1 ∧ nTriv E U χ.1 = Fintype.card (ι χ ⊕ Fin (n + 1))) ∧
      Associated (init (germ (xi W E K) U χ.1)) (Δ χ) := fun χ => by
    obtain ⟨d, hn, h, a⟩ := lead_germ_xi (W := W) hp (chS χ) ((chS χ).lined hp hK (nq χ) (t χ)) hU
      (Set.union_subset (fun _ h => TU h.1) (Set.iUnion_subset fun i => prime_subset hU.stable (.inl (by rw [eq]; exact mem _)))) (t χ) (by
        rintro w ((h | h) | h) tw
        · obtain ⟨i, hi⟩ := hv.surj w ⟨h, lev _ χ.2 w h tw⟩
          exact Set.mem_iUnion.2 ⟨.inl ⟨i, tw.of_mem (mem_prime_comm hi)⟩, hi⟩
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
          exact Set.mem_iUnion.2 ⟨.inr i, hi⟩
        · obtain ⟨φ, hφ, -, k⟩ := frob w h
          exact absurd (tw φ hφ.mem_D) (k _ χ.2))
    have d0 := a.ne_zero_iff.2 (pr χ).ne_zero
    exact ⟨⟨order_of_lead h d0, hn⟩, (Associated.of_eq (init_of_lead h d0)).trans a⟩
  refine ⟨hU, ⟨_, .inl (mem (.inr 0)), (new.deep 0).moving.not_mem_pPlaces, fun χ h => t' χ h 0⟩,
    fun χ h => (ld ⟨χ, h⟩).2.symm.prime (pr _), fun χ h => (ld ⟨χ, h⟩).1.1, fun χ h ψ k a => ?_⟩
  obtain ⟨u, hu⟩ := (ld ⟨ψ, k⟩).2.symm.trans (a.symm.trans (ld ⟨χ, h⟩).2)
  obtain ⟨b, -, hb⟩ := PolyFn.eq_of_isUnit u.isUnit
  refine congrArg Subtype.val (sep ⟨χ, h⟩ ⟨ψ, k⟩ b fun x y => ?_)
  obtain ⟨c, hc, l, e⟩ := dirs x y
  have := congrArg (PolyFn.ev l) hu
  simp only [Δ, map_mul, hb, ev_formFn, e, form_smul, AlgHom.commutes, Algebra.algebraMap_self_apply] at this
  have _ := zpFinite hU
  have deg := ((ch χ h).mono hU TU).smooth.degree_eq ((ch ψ k).mono hU TU).smooth (lead_init (germ (xi W E K) U χ))
    (lead_init (germ (xi W E K) U ψ)) a ((ld ⟨ψ, k⟩).2.ne_zero_iff.2 (pr _).ne_zero)
  rw [(ld ⟨χ, h⟩).1.1, (ld ⟨ψ, k⟩).1.1, (ld ⟨χ, h⟩).1.2, (ld ⟨ψ, k⟩).1.2, ENat.toNat_coe, ENat.toNat_coe] at deg
  rw [deg, mul_assoc, mul_comm _ b] at this
  exact (mul_left_cancel₀ (pow_ne_zero _ hc) this).symm

variable (W) in
theorem exists_separates (hp : p ≠ 2) (hK : K ≤ E.E) (hT : IsLevel K T) (fin : 𝒳.Finite) (ch : ∀ χ ∈ 𝒳, IsCh T χ)
    (lev : ∀ χ ∈ 𝒳, ∀ w ∈ T, TrivOn χ w.D → w.IsDeep K) (g : K.toSubgroup) (hg : eps p g = 1) (hχ : ∀ χ ∈ 𝒳, χ g ≠ 1) :
    ∃ U, T ⊆ U ∧ (∀ w ∈ U \ T, w.IsDeep K) ∧ (∀ S ⊆ T, IsLevel K S → Chain K.toSubgroup S U) ∧ Separates E W 𝒳 U := by
  obtain ⟨T₀, l, _, h0, d0, -, h⟩ := exists_two_directions_ordinary hp hK hT
  obtain ⟨g₀, _, e0, -, l0, -⟩ := h _ (.inl rfl)
  obtain ⟨V, k, am, dV⟩ := exists_ample hp hK (hT.union h0.toIsPrimeSet)
  obtain ⟨k1, k2⟩ := Set.union_subset_iff.1 k
  have dV' : ∀ w ∈ V, w ∉ T → w.IsDeep K := fun w a b => by
    by_cases c : w ∈ T₀
    exacts [d0 w ⟨c, fun h => b (hT.pPlaces_subset h)⟩, dV w ⟨a, fun h => h.elim b c⟩]
  obtain ⟨g', e', h', l'⟩ : ∃ g' : K.toSubgroup, eps p g' = 1 ∧ (∀ χ ∈ 𝒳, χ g' ≠ 1) ∧ l (toCl _ T₀ g') ≠ 1 := by
    by_cases c : l (toCl _ T₀ g) = 1
    swap; exact ⟨g, hg, hχ, c⟩
    obtain ⟨n, hn⟩ := (fin.eventually_all (l := Filter.atTop) (p := fun χ (n : ℕ) => χ g₀ ^ p ^ n = 1) |>.2 fun χ h => by
      obtain ⟨n, hn⟩ := (ch χ h).pow_eq
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      exact orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one (x := χ g₀) (DFunLike.congr_fun hn g₀)).trans (pow_dvd_pow p hm))).exists
    exact ⟨g * g₀ ^ p ^ n, by simp [hg, mem_epsKer.1 e0], fun χ h => by simpa [hn χ h] using hχ χ h,
      by simp [c, l0, (Fact.out : p.Prime).ne_zero]⟩
  obtain ⟨U, k3, dU, c, s⟩ := exists_separates_aux (W := W) hp hK am.level fin (fun χ h => (ch χ h).mono am.level k1)
    (fun χ h w a t => by by_cases b : w ∈ T; exacts [lev χ h w b t, dV' w a b]) (l.comp (Cl.map le_rfl k2)) g' e' h' (by simpa using l')
  exact ⟨U, k1.trans k3, fun w h => by by_cases b : w ∈ V; exacts [dV' w b h.2, dU w ⟨h.1, b⟩],
    fun S a b => (am.chain b (a.trans k1)).trans c, s⟩

end ArtinSoluble.C
