import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.UniformExponent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IntegralForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset Lines MatRep
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : Z.Twist K} {c : fr.Vec (𝕌 p)} {u₀ : 𝕌 p} {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

variable (S F) in
def Normed : Prop := ∀ T, IsLevel K.toSubgroup T → S ⊆ T → ∀ w ∉ T, ∀ φ : K.toSubgroup, w.IsFrob K φ → ∃ u, IsUnit u ∧
  ∀ χ c, Fin0 T fr χ c → Mix.val (F (T ∪ w.prime K)) χ c = ev T W χ (u * (1 - of W (toCl _ T φ))) * Mix.val (F T) χ c

theorem Normed.prod (hF : Normed U F) (k : U ⊆ S) (hS : IsLevel K S) {ι : Type} {v : ι → Place p} (hv : ∀ i, v i ∉ S)
    (inj : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j) {φ : ι → K.toSubgroup} (hφ : ∀ i, (v i).IsFrob K (φ i)) (s : Finset ι)
    (e : T = S ∪ ⋃ i ∈ s, (v i).prime K) : ∃ u, IsUnit u ∧
      ∀ χ c, Fin0 S fr χ c → Mix.val (F T) χ c = ev S W χ ((∏ i ∈ s, (1 - of W (toCl _ S (φ i)))) * u) * Mix.val (F S) χ c := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => obtain rfl : T = S := by simpa using e
             exact ⟨1, by simp⟩
  | insert i s hi ih =>
    rw [set_biUnion_insert, Set.union_comm ((v i).prime _), ← Set.union_assoc] at e
    subst e
    have hT := hS.union (isPrimeSet_biUnion v s)
    obtain ⟨u, hu, e⟩ := hF _ hT (k.trans Set.subset_union_left) (v i) (fun h => h.elim (hv i) (notMem_biUnion inj hi)) _ (hφ i)
    obtain ⟨u', hu', e'⟩ := ih rfl
    refine ⟨_, (hu.map (lower K.toSubgroup W Set.subset_union_left)).mul hu', fun χ c h => ?_⟩
    rw [e χ c (h.mono Set.subset_union_left), e' χ c h, ← ev_lower h.toIsPt hS hT Set.subset_union_left, prod_insert hi]
    simp only [map_mul, map_sub, map_one, push_of, map_toCl, inclusion_self]; ring

theorem trivOn_toCl (hw : w ∉ S) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) (e : toCl _ S φ = 1) : TrivOn (toCl K.toSubgroup S).toMonoidHom w.D :=
  fun g hg => (Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective).1 (hφ.D_le (H := (toCl K.toSubgroup S).toMonoidHom.ker.map K.toSubgroup.subtype)
    (K.isClosed.isClosedMap_subtype_val _ (isClosed_eq (toCl K.toSubgroup S).continuous continuous_const))
    (fun x hx => ⟨⟨x, hx.2⟩, Z.unrOut_toCl w hw _ hx.1, rfl⟩) ⟨φ, e, rfl⟩ ⟨hg, g.2⟩)

theorem tame_le {l} (h : l ∈ DirectionsTrivialOn K T (pPlaces p)) : l ∈ V t K T := fun w ⟨v, hv, e⟩ => h w (above_conn_subset ⟨v, hv.1, e⟩)

theorem primeSet_diff (hT : IsPrimeSet K T) (hS : IsStable K S) : IsPrimeSet K.toSubgroup (T \ S) :=
  ⟨fun g hg v hv => ⟨hT.stable g hg v hv.1, fun e => hv.2 (by simpa using hS _ (inv_mem hg) _ e)⟩, hT.finite.subset (Set.image_mono Set.diff_subset)⟩

variable (fr W) in
theorem exists_unramified (ht : t.Good) (hK : t.Over K) (hS : IsLevel K S) {n} {Q : Fin n → Marked p} (h : Test K S T Q) :
    ∃ l ∈ V t K T, ∃ (m : ℕ) (φ : Fin m → K.toSubgroup), (∀ i, ∃ w ∈ T \ (S ∪ primes K Q), w.IsFrob K (φ i)) ∧
      ∀ F : ∀ T, fr.Form T W, Normed S F → ∃ u, IsUnit u ∧ ∃ z : 𝕌 p, z = ∏ i, -algebraMap W _ (algebraMap ℤ_[p] W (l (toCl _ T (Lines.inK _ (Q i).φ))).toAdd) ∧ z ≠ 0 ∧
        ∀ χ c, Fin0 S fr χ c → coeff n (along (F T) (ev T W χ) c l) = z * ev S W χ ((∏ i, (1 - of W (toCl _ S (φ i)))) * u) * Mix.val (F S) χ c := by
  have new := h.new
  have pQ := isPrimeSet_primes K.toSubgroup Q
  have k : S ⊆ T \ primes K Q := fun w hw => ⟨h.le hw, fun e => by
    obtain ⟨i, hi⟩ := new.isReps.surj w e; exact new.not_mem i (prime_subset hS.stable hw (mem_prime_comm hi))⟩
  have hV : IsLevel K.toSubgroup (T \ primes K Q) := ⟨primeSet_diff h.level.toIsPrimeSet pQ.stable, hS.pPlaces_subset.trans k⟩
  have := zpFinite hV
  have := zpFinite h.level
  have pA := primeSet_diff h.level.toIsPrimeSet (hS.union pQ).stable
  obtain ⟨m, v, hv⟩ := pA.exists_reps
  choose φ hφ using fun i => (v i).exists_isFrob K
  obtain ⟨l, hl, ne⟩ := h.dir
  refine ⟨_, comp_mem le_rfl Set.diff_subset (tame_le hl), m, fun i => ⟨_, (hφ i).mem⟩, fun i => ⟨_, hv.mem i, hφ i⟩, fun F hF => ?_⟩
  have fQ : ∀ i, (Q i).w.IsFrob K (Lines.inK K.toSubgroup (Q i).φ) := fun i => by rw [coe_φ (new.deep i)]; exact (new.deep i).isFrob
  obtain ⟨u, hu, e⟩ := hF.prod (T := T) k hV (fun i e => e.2 (new.isReps.mem i)) new.inj fQ univ (by
    simp only [mem_univ, Set.iUnion_true]; exact (Set.diff_union_of_subset (Set.subset_union_right.trans h.subset)).symm)
  obtain ⟨u', hu', e'⟩ := hF.prod (T := T \ primes K Q) (φ := fun i => ⟨_, (hφ i).mem⟩) le_rfl hS (fun i e => (hv.mem i).2 (.inl e)) hv.inj hφ univ
    (subset_antisymm (fun w hw => or_iff_not_imp_left.2 fun n => by
      obtain ⟨i, h⟩ := hv.surj w ⟨hw.1, not_or.2 ⟨n, hw.2⟩⟩; exact Set.mem_iUnion₂.2 ⟨i, mem_univ _, h⟩)
      (Set.union_subset k (Set.iUnion₂_subset fun i _ => (prime_subset pA.stable (hv.mem i)).trans (Set.diff_subset_diff_right Set.subset_union_right))))
  refine ⟨_, (hu.map (lower K.toSubgroup W k)).mul hu', _, rfl, prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (padic_ne_zero W _ (by simpa using ne i)), fun χ c a => ?_⟩
  have aV := (a.mono k).toIsPt
  have z := aV.along_eq_zero hV ![fun g => lower K.toSubgroup W Set.diff_subset (F T g), F _] c
    (.X 0 - .C ((∏ i, (1 - of W (toCl _ _ (Lines.inK K.toSubgroup (Q i).φ)))) * u) * .X 1) l
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] at z
  replace z := z fun ψ b fin eq => .trans (by simp only [Mix.val, Function.comp_def, ev_lower b hV h.level]) (e ψ c ⟨b, by simpa using fin.mul a.fin,
    isSen_congr a.sen fun i g hg => by simp [up, eq g (tame_le (t := t) hl _ (fr.place_mem ht hK i) g hg)]⟩)
  have ld := (((Lead.prod univ fun i _ => lead_euler (ev _ W χ) l (g := toCl _ _ (Lines.inK _ (Q i).φ)) (by
    rw [← ev_lower a.toIsPt hS hV k]; simp [h.test])).mul (.zero (ser (ev _ W χ) l u))).mul (.zero (along (F _) (ev _ W χ) c l))).coeff
  rw [← map_prod, ← map_mul, ← z, show ∑ _ : Fin n, 1 + 0 + 0 = n by simp,
    show constantCoeff (along (F _) (ev _ W χ) c l) = Mix.val (F (T \ primes K Q)) χ c by simp [along, Mix.val, Function.comp_def], e' χ c a] at ld
  refine .trans (by simp only [along, ser_push, ev_comp aV hV h.level]) (ld.trans ?_)
  simp only [map_mul, constantCoeff_ser, ev_lower a.toIsPt hS hV k, ContinuousMonoidHom.comp_toFun, map_toCl, inclusion_self]; ring

variable (S u₀ F d) in
structure IsZ : Prop where
  norm : ‖u₀‖ = 1
  low : ∀ S T (k : S ⊆ T), lower K.toSubgroup W k (d T) = d S
  const : ∀ T, IsLevel K.toSubgroup T → ∀ f : _ →ₐ[W] 𝕌 p, ∀ l ∈ V t K T, ser f l (d T) = PowerSeries.C (f (d T))
  form : ∀ T, IsLevel K.toSubgroup T → S ⊆ T → fr.IsForm (F T)
  val : ∀ T, IsLevel K.toSubgroup T → S ⊆ T → ∀ χ c, Fin0 T fr χ c → Mix.val (F T) χ c = u₀ * ev T W χ (d T) * t.zero K T fun g => up χ g
  normed : Normed S F

theorem IsZ.mono (h : IsZ S u₀ F d) (k : S ⊆ U) : IsZ U u₀ F d :=
  ⟨h.norm, h.low, h.const, fun T a b => h.form T a (k.trans b), fun T a b => h.val T a (k.trans b), fun T a b => h.normed T a (k.trans b)⟩

variable (Δ) in
def AllXi : Prop := ∀ T, IsLevel K.toSubgroup T → (etale t T).Nonempty → fr.IsXi (Δ T)

theorem wide_mono (h : Wide t K S) (hT : IsLevel K T) (k : S ⊆ T) : Wide t K T :=
  ⟨hT, h.et.mono (Set.diff_subset_diff_left k), h.onto.imp fun _ h => ⟨h.1.trans k, h.2⟩⟩

theorem AllXi.normed (h : AllXi Δ) (H : Input t) (hK : t.Over K) (hS : Wide t K S) : Normed S Δ := fun T hT k w hw _ hφ =>
  have a := wide_mono hS hT k
  have b := wide_mono a (hT.union (w.isPrimeSet_prime K)) Set.subset_union_left
  ((h T hT a.et).norm H.odd H.good hK hT hw hφ (h _ b.level b.et)).imp fun _ e => ⟨e.1, fun χ c a => e.2 χ c a.toIsPt a.fin a.sen⟩

theorem Input.kurihara (H : Input t) (hK : t.Over K) {S₀} {a : ℤ_[p]ˣ} (cr : Cross t K S₀ U W a) (kU : U ⊆ S) (deep : ∀ w ∈ S \ S₀, w.IsDeep K)
    (wide : Wide t K S) (hF : IsZ S u₀ F d) (hΔ : AllXi Δ) {n} {Q : Fin n → Marked p} (h : Test K S T Q) {𝔽 : Type} [Field 𝔽]
    (f : Iwasawa W (Cl K.toSubgroup S) →+* 𝔽) (reg : ∀ w ∈ T \ primes K Q, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ f (1 - of W (toCl _ S g)) ≠ 0 ∧ (w ∉ S → w.IsFrob K g)) :
    ∃ x y : Iwasawa W (Cl K.toSubgroup S), f x ≠ 0 ∧ (a = 1 → x ∣ y) ∧ ∀ l ∈ V t K T, ∀ i ≤ n, ∀ χ, IsPt S χ → IsOfFinOrder χ → ∀ ψ c c', IsPt S ψ →
      (∀ x, ev S W ψ x = ev S W χ (push W (pw _ (a : ℤ_[p])) x)) → fr.BK .univ χ c → fr.BK .univ ψ c' →
      Mix.val ((x * 0 ^ (n - i)) • F S) χ c * Mix.val (taylor h.le l n (Δ T)) ψ c' = Mix.val (y • taylor h.le l i (F T)) χ c * Mix.val (Δ S) ψ c' := by
  have hS := wide.level
  have hT := h.level
  have new := h.new
  have et := (wide_mono wide hT h.le).et
  have := zpFinite hS
  obtain ⟨l', hl', _, φ, hφ, un⟩ := exists_unramified W fr H.good hK hS h
  obtain ⟨u, hu, z, ez, z0, e1⟩ := un F hF.normed
  obtain ⟨u', -, z', ez', -, e2⟩ := un Δ (hΔ.normed H hK wide)
  obtain rfl := ez.trans ez'.symm
  clear ez ez' un
  have fE : f (∏ i, (1 - of W (toCl _ S (φ i)))) ≠ 0 := by
    rw [map_prod]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    obtain ⟨w, hw, fr⟩ := hφ i
    obtain ⟨n1, n2⟩ := not_or.1 hw.2
    obtain ⟨g, -, ne, fr'⟩ := reg w ⟨hw.1, n2⟩
    rwa [Z.unrOut_toCl.frob_eq n1 fr (fr' n1)]
  generalize ∏ i, (1 - of W (toCl _ S (φ i))) = E at e1 e2 fE
  obtain ⟨m, v, hv⟩ := (primeSet_diff hT.toIsPrimeSet (isPrimeSet_primes K.toSubgroup Q).stable).exists_reps
  choose g gD g0 _ using fun i => reg _ (hv.mem i)
  refine ⟨(∏ i, (1 - of W (toCl _ S (g i)))) * (E * u), (∏ i, (1 - of W (toCl _ S (g i)))) * push W (pw _ (a : ℤ_[p])) (E * u'), ?_, ?_,
    fun l hl j hj χ hχ fin ψ c₁ c₂ hψ pow b1 b2 => ?_⟩
  · rw [map_mul, map_mul, map_prod]; exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => g0 i) (mul_ne_zero fE (hu.map f).ne_zero)
  · rintro rfl
    rw [endo_eq (p := p) (push W _) fun g => by rw [push_of, Units.val_one, padicPow_one₂]]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ hu.dvd)
  rw [val_smul, val_smul, map_mul, map_pow, map_zero, map_mul _ (∏ _, _), map_mul _ (∏ _, _), ← pow]
  simp only [mul_assoc]
  rw [mul_eq_mul_left_iff, or_iff_not_imp_right]
  intro ne
  have ch := hχ.isCh hS fin
  obtain ⟨b, r, hr⟩ : ∃ b : ℕ, (orderOf (up χ) : ℤ_[p]) ∣ a - b := by
    obtain ⟨N, e⟩ := ch.orderOf_eq
    exact ⟨a.1.appr N, by rw [e, Nat.cast_pow]; exact Ideal.mem_span_singleton.1 (a.1.appr_spec N)⟩
  have eb : up ψ = up χ ^ b := MonoidHom.ext fun g => Units.ext (by
    obtain ⟨g', e⟩ := toCl_surjective _ _ (pw _ r (toCl _ S g))
    rw [← hψ.ev_of (W := W) hS, pow, push_of, eq_add_of_sub_eq hr, padicPow_add₂, padicPow_mul₂, padicPow_natCast₃, padicPow_natCast₃, ← e, ← map_pow, ← map_pow, ← map_mul, hχ.ev_of hS,
      map_mul, map_pow, apply_pow_orderOf]; simp)
  have fin' : IsOfFinOrder ψ := (show ψ = χ ^ b from DFunLike.ext _ _ fun g => Units.map_injective (f := (emb (p := p)).toMonoidHom) emb.injective
    (by simpa [up] using DFunLike.congr_fun eb g)) ▸ fin.pow
  obtain ⟨c, s1⟩ := fr.exists_isSen ch
  have s2 : fr.IsSen (up ψ) c := isSen_congr s1 fun _ g _ => by
    have := ((euler_associated_one_sub_padicPow W a (toCl _ S g)).map (ev S W χ)).eq_zero_iff
    simp only [map_sub, map_one, sub_eq_zero] at this
    rwa [← push_of, ← pow, hψ.ev_of hS, hχ.ev_of hS, eq_comm, Units.val_eq_one, @eq_comm _ 1, Units.val_eq_one] at this
  obtain ⟨r₁, h1⟩ := (s1.spans H.odd H.good hK fin).ratio (W := W) H.odd H.good hK b1
  obtain ⟨r₂, h2⟩ := (s2.spans H.odd H.good hK fin').ratio (W := W) H.odd H.good hK b2
  rw [h1 S _ hS hχ (hF.form S hS le_rfl), h1 S _ hS hχ (isForm_taylor H.good hK (hF.form T hT h.le) hS hT _ hl j),
    h2 S _ hS hψ ((hΔ S hS wide.et).isForm H.odd H.good hK hS), h2 S _ hS hψ (isForm_taylor H.good hK ((hΔ T hT et).isForm H.odd H.good hK hT) hS hT _ hl n),
    val_taylor hχ hS hT, val_taylor hψ hS hT]
  have ln : ∀ w ∈ T, TrivOn (up χ) w.D → w ∈ primes K Q := fun w hw tw => by_contra fun n => ne (by
    obtain ⟨i, hi⟩ := hv.surj w ⟨hw, n⟩
    rw [map_prod]; exact prod_eq_zero (mem_univ i) (by simp [hχ.ev_of hS, tw.of_mem (mem_prime_comm hi) _ (gD i)]))
  have tr : ∀ w ∈ primes K Q, TrivOn (toCl K.toSubgroup S).toMonoidHom w.D := fun w hw => by
    obtain ⟨i, hi⟩ := new.isReps.surj w hw
    exact (trivOn_toCl (new.not_mem i) (by rw [coe_φ (new.deep i)]; exact (new.deep i).isFrob) (h.test i)).of_mem hi
  have dp : ∀ w ∈ primes K Q, w.IsDeep K := fun w hw => by obtain ⟨i, g, rfl⟩ := mem_primes.1 hw; exact (new.deep i).deep.smul g.2
  have hn : nT t T (up χ) = n := (nPrimes_eq (Z := {w ∈ etale t T | TrivOn (up χ) w.D}) (u := fun i => (Q i).w)
    ⟨fun i => ⟨⟨h.subset (.inr (new.isReps.mem i)), fun a => (new.deep i).moving.not_mem_pPlaces (above_conn_subset a)⟩,
      fun g hg => ch.eq_one (tr _ (new.isReps.mem i) g hg)⟩, fun w hw => new.isReps.surj w (ln w hw.1.1 hw.2), new.inj⟩).trans (Fintype.card_fin n)
  have key := cr T (kU.trans h.le) (fun w hw => by_contra fun n => n (h.aux w ⟨hw.1, fun e => n (e.elim (fun e => deep w ⟨e, hw.2⟩) (dp w))⟩).1) _ (ch.mono hT h.le)
    (fun w hw e => ⟨dp w (ln w hw.1 e), fun g hg => by simpa using congrArg (Cl.map le_rfl kU) (tr w (ln w hw.1 e) g hg)⟩) b ⟨r, hr⟩ fr _ c (hΔ T hT et) s1 l hl l' hl' j (hj.trans hn.ge)
  rw [hn, ← eb, ← ((pt_mono hψ h.le).isCh hT fin').eq_pt _ ((pt_mono hψ h.le).ev_of hT), e2 ψ c ⟨hψ, fin', s2⟩] at key
  have al := fun l hl => along_eq_thetaZeroGerms (l := l) H.good hK hT (H.zero ⟨.one hT, hK, et⟩) (hF.val T hT h.le) ⟨pt_mono hχ h.le, fin, s1⟩ hl
  have k1 := e1 χ c ⟨hχ, fin, s1⟩
  rw [al _ ‹_›, hF.const T hT _ _ ‹_›, ← map_mul PowerSeries.C, coeff_C_mul] at k1
  rw [al _ hl, hF.const T hT _ _ hl, ← map_mul PowerSeries.C, coeff_C_mul]
  apply mul_left_cancel₀ z0
  linear_combination -r₁ * r₂ * (u₀ * ev T W χ (d T) * key + 0 ^ (n - j) * coeff n (along (Δ T) (ev T W ψ) c l) * k1)

end ArtinSoluble.C.Mix.Wt0
