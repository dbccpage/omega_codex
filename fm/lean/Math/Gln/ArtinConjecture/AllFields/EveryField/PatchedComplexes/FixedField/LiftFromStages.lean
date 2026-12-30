import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.ChoiceOfPrimes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
open IsLocalRing
variable {p N : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {G A : Type} [CommGroup G] [CommRing A] [IsLocalRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem exists_coord (dp : S.IsDeep) (v : Tame S) : ∃ c : S.H →* Multiplicative ℤ_[p], ∀ u : Tame S, c u.φ = 1 ∧ c u.τ = if v = u then .ofAdd 1 else 1 := by
  have d := (dp _ (S.mem_primes.1 v.1.2)).resolve_left v.2
  have t := isTau_tau v.2
  have φ := isFrob_frob v.1.1
  obtain ⟨f, fτ, fφ, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := ⟨v.1.1.place, Gal.tau v.1.1, Gal.frob v.1.1⟩) ⟨{ moving := d.1, isTau := t, isFrob := φ }, d⟩
  let f₁ : v.1.1.D →ₜ* Multiplicative ℤ_[p] := .comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst⟩ f
  obtain ⟨g, hg⟩ := Cl.exists_lift (S := .univ) (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f₁ (by simp)
  have k (x : v.1.1.D) : g (S.proj v.1 (S.loc v.1.1.place x)) = .ofAdd (f x).toAdd.1 := by
    rw [S.loc_place, S.proj_incl, show cl v.1.1.D .univ x = toCl _ _ x from dif_pos x.2, hg]; rfl
  refine ⟨(g.comp (S.proj v.1)).toMonoidHom, fun u => show g (S.proj v.1 _) = _ ∧ g (S.proj v.1 _) = _ from ?_⟩
  split_ifs with e
  · subst e
    exact ⟨(k ⟨_, φ.mem_D, φ.1⟩).trans (by rw [fφ _ rfl]; rfl), (k ⟨_, Place.I_le_D _ t.1.1, t.1.2⟩).trans (by rw [fτ _ rfl]; rfl)⟩
  · simp only [Tame.φ, Tame.τ, S.loc_place, S.proj_incl_of_ne fun h => e (Subtype.ext (Subtype.ext h)), map_one, and_self]

theorem exists_zpow {g : G} {k : ℕ} (h : g ^ p ^ k = 1) : ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g := by
  obtain ⟨f, e⟩ : ∃ f : ZMod (p ^ k) →+ Additive G, f (1 : ℤ) = .ofMul g :=
    ⟨ZMod.lift _ ⟨zmultiplesHom _ (.ofMul g), (zpow_natCast g _).trans h⟩, (ZMod.lift_coe ..).trans (one_zsmul _)⟩
  rw [Int.cast_one] at e
  exact ⟨AddMonoidHom.toMultiplicativeLeft (f.comp (PadicInt.toZModPow k).toAddMonoidHom), by simp [e]⟩

theorem exists_group (st : ∀ j, IsSt p (R j)) : ∃ (G : Type) (_ : CommGroup G) (ι : G →* StageRingProduct R), (∀ a, (∃ g, ι g = a) ↔ ∀ i, IsNilpotent (a i - 1)) ∧
    ∀ g, ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g := by
  choose k o using fun j => exists_exponent (st j)
  refine ⟨∀ i : StageIndex₂, rootsOfUnity (p ^ k i.1) (R i.1), inferInstance, ⟨⟨fun g i => (g i).1.1, rfl⟩, fun _ _ => rfl⟩,
    fun a => ⟨?_, fun h => ⟨fun i => rootsOfUnity.mkOfPowEq _ (o _ _ (h i)), rfl⟩⟩, fun g => ?_⟩
  · rintro ⟨g, rfl⟩ i; exact nil_of_pow (st _) ((mem_rootsOfUnity' _ _).1 (g i).2)
  choose f e using fun i => exists_zpow (p := p) (g := g i) (k := k i.1) (Subtype.ext (g i).2)
  exact ⟨MonoidHom.pi f, funext e⟩

omit hp in
theorem mem_max {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) (st : ∀ j, IsSt p (R j)) (b : A) : b ∈ maximalIdeal A ↔ ∃ a : StageRingProduct R, (∀ i, IsNilpotent (a i)) ∧ x a = b := by
  obtain ⟨r, g, -, ker⟩ := l.ker
  have c {a b : StageRingProduct R} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : x a = x b := by
    rw [← sub_eq_zero, ← x.map_sub, ker]; exact fun n => h.mono fun i e => by simp [e]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := l.surj b
    refine ⟨fun i => if IsUnit (a i) then 0 else a i, fun i => ?_, c ((Ultrafilter.eventually_not.2 fun u => ?_).mono fun i (h : ¬ IsUnit (a i)) => if_neg h)⟩
    · dsimp only; split_ifs with u; exacts [.zero, (nil_iff (st _) _).2 u]
    exact h (.of_mul_eq_one (x fun i => Ring.inverse (a i)) (by rw [← x.map_mul, ← x.map_one]; exact c (u.mono fun i => Ring.mul_inverse_cancel _)))
  · rintro ⟨a, h, rfl⟩ u
    obtain ⟨b, e⟩ := l.surj.exists.1 u.exists_right_inv
    have : IsUnit (1 - a * b) := Pi.isUnit_iff.2 fun i => IsNilpotent.isUnit_one_sub ((nilradical _).mul_mem_right (b i) (h i))
    simpa [e] using this.map x

variable [IsNoetherianRing A]

theorem padicInt_monoidHom_ext (m : (p : A) ∈ maximalIdeal A) {f f' : Multiplicative ℤ_[p] →* A} (h : ∀ a, f a - 1 ∈ maximalIdeal A) (h' : ∀ a, f' a - 1 ∈ maximalIdeal A)
    (e : f (.ofAdd 1) = f' (.ofAdd 1)) (a) : f a = f' a := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
  obtain ⟨k, c, rfl⟩ : ∃ (k : ℕ) (c : Multiplicative ℤ_[p]), a = .ofAdd 1 ^ k * c ^ p ^ n := by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.toAdd.appr_spec n)
    exact ⟨a.toAdd.appr n, .ofAdd c, Multiplicative.toAdd.injective (by simp [← e])⟩
  simp only [map_mul, map_pow, e, smul_eq_mul, Ideal.mul_top]
  exact .mul .rfl ((SModEq.pow_pow_add_one m ((SModEq.sub_mem.2 (h c)).trans (SModEq.sub_mem.2 (h' c)).symm) n).mono (Ideal.pow_le_pow_right n.le_succ))

theorem lift_chr (m : (p : A) ∈ maximalIdeal A) (dp : S.IsDeep) (π : G →* A) (rg : ∀ a, (∃ g, π g = a) ↔ a - 1 ∈ maximalIdeal A)
    (zp : ∀ g, ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g) (δ : S.H →* A) (sm : ∀ a, δ a - 1 ∈ maximalIdeal A) (tors : ∀ a, IsOfFinOrder a → δ a = 1)
    (P : Tame S → G → G → Prop) (ex : ∀ (v : Tame S) a, π a = δ v.φ → ∃ b, π b = δ v.τ ∧ P v a b) :
    ∃ d : S.H →* G, (∀ a, π (d a) = δ a) ∧ (∀ a, IsOfFinOrder a → d a = 1) ∧ ∀ v : Tame S, P v (d v.φ) (d v.τ) := by
  choose pw one using zp
  have ext {g} {f : Multiplicative ℤ_[p] →* S.H} (e : π g = δ (f (.ofAdd 1))) (a) : π (pw g a) = δ (f a) :=
    padicInt_monoidHom_ext m (f := π.comp (pw g)) (f' := δ.comp f) (fun _ => (rg _).1 ⟨_, rfl⟩) (fun _ => sm _) (by simpa [one]) a
  obtain ⟨d, e, t⟩ : ∃ d : S.H →* G, (∀ a, π (d a) = δ a) ∧ ∀ a, IsOfFinOrder a → d a = 1 := by
    obtain ⟨n, q, s, qs, t⟩ := IsFiniteZpModule.exists_torus (p := p) S.H
    let f (k) := s.toMonoidHom.comp (AddMonoidHom.single (fun _ => ℤ_[p]) k).toMultiplicative
    choose g e using fun k => (rg _).2 (sm (f k (.ofAdd 1)))
    refine ⟨∏ k, (pw (g k)).comp ((IsFiniteZpModule.coord k).comp q).toMonoidHom, fun a => ?_, fun a h => by simp [(t a).1 h]⟩
    rw [MonoidHom.finset_prod_apply, map_prod]
    simp only [MonoidHom.comp_apply, fun k => ext (e k)]
    change ∏ k, δ (s (.ofAdd (Pi.single k ((q a).toAdd k)))) = _
    rw [← map_prod, ← map_prod, ← ofAdd_sum, Finset.univ_sum_single, ofAdd_toAdd, ← div_mul_cancel (s _) a, δ.map_mul, tors _ ((t _).2 (by simp [qs])), one_mul]
  choose b eb h using fun v : Tame S => ex v _ (e _)
  choose c cφ cτ using exists_coord dp
  have z (v : Tame S) := ext (g := b v * (d v.τ)⁻¹) (f := 1) (by rw [π.map_mul, eb, ← e, ← π.map_mul]; simp)
  refine ⟨d * ∏ v : Tame S, (pw (b v * (d v.τ)⁻¹)).comp (c v), fun a => by simp [e, z], fun a o => ?_, fun v => by simpa [cφ, cτ, apply_ite (pw _), one] using h v⟩
  have (v : Tame S) : c v a = 1 := ((c v).isOfFinOrder o).eq_one'
  simp [t a o, this]

theorem lift {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) (st : ∀ j, IsSt p (R j)) (dp : S.IsDeep) {y : Datum N A S} (h : y.Small) (tors : ∀ i a, IsOfFinOrder a → y.δ i a = 1) :
    ∃ z : Datum N (StageRingProduct R) S, z.Ok ∧ z.map x = y ∧ (∀ i a, IsOfFinOrder a → z.δ i a = 1) ∧ (y.Numbered → z.Numbered) := by
  obtain ⟨G, _, ι, im, zp⟩ := exists_group st
  have mx := mem_max l st
  have rg (a) : (∃ g, x (ι g) = a) ↔ a - 1 ∈ maximalIdeal A := by
    refine .trans ⟨fun ⟨g, e⟩ => ⟨ι g - 1, (im _).1 ⟨g, rfl⟩, by simp [e]⟩, fun ⟨b, n, e⟩ => ?_⟩ (mx _).symm
    exact ((im (b + 1)).2 fun i => by simpa using n i).imp fun g k => by simp [k, e]
  choose η nil eη using fun v i => (mx _).1 (h.η v i)
  choose d e t num using fun i => lift_chr ((mx _).2 ⟨p, fun i => (st i.1).nil, map_natCast x p⟩) dp (x.toMonoidHom.comp ι) rg zp ((Units.coeHom A).comp (y.δ i)) (h.δ i)
    (fun a o => by simp [tors i a o]) (fun v a b => y.Numbered → ι b = 1 + ∑ k, η v k * (ι a - 1) ^ k.1) fun v a (e : x (ι a) = y.δ i v.φ) => by
      by_cases n : y.Numbered; swap
      · exact ((rg _).2 (h.δ i v.τ)).imp fun _ e => ⟨e, n.elim⟩
      refine ((im (1 + ∑ k, η v k * (ι a - 1) ^ k.1)).2 fun j => ?_).imp fun b k => ⟨by simp [k, e, eη, n.τ, Datum.poly, Polynomial.eval_finset_sum], fun _ => k⟩
      rw [Pi.add_apply, Pi.one_apply, add_sub_cancel_left, Finset.sum_apply]
      exact (nilradical _).sum_mem fun k _ => Ideal.mul_mem_right _ _ (nil v k j)
  have e (i a) : x (ι (d i a)) = y.δ i a := e i a
  have s (v : Tame S) (k) : ∃ s, x s = y.s v k ∧ (y.Numbered → s = esym (fun i => ι (d i v.φ)) k) := by
    by_cases n : y.Numbered
    exacts [⟨esym (fun i => ι (d i v.φ)) k, by simp [n.s, esym, e], fun _ => rfl⟩, (l.surj _).imp fun _ e => ⟨e, n.elim⟩]
  choose s es ns using s
  exact ⟨⟨fun i => (ι.comp (d i)).toHomUnits, η, s⟩, ⟨dp, st, fun j => ⟨fun i a => (nil_iff (st _) _).1 ((im _).1 ⟨d i a, rfl⟩ j), fun v i => (nil_iff (st _) _).1 (nil v i j)⟩⟩,
    Datum.ext (funext fun i => MonoidHom.ext fun a => Units.ext (e i a)) (funext₂ eη) (funext₂ es), fun i a o => Units.ext (by simp [t i a o]),
    fun n => ⟨fun v => funext (ns v · n), fun v i => by simp [num i v n, Datum.poly, Polynomial.eval_finset_sum]⟩⟩

theorem ok_of_small_of_isDeep {y : Datum N A S} (h : y.Small) (dp : S.IsDeep) (m : ¬ IsUnit (p : A)) : y.st.Ok := by
  have nil (j) {a : A} (h : ¬ IsUnit a) : IsNilpotent (Ideal.Quotient.mk (maximalIdeal A ^ (j + 1)) a) :=
    ⟨j + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h _⟩
  have st (j) : IsSt p (A ⧸ maximalIdeal A ^ (j + 1)) := by
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self (Nat.add_one_ne_zero j)))
    have k : ∀ x : A ⧸ maximalIdeal A ^ (j + 1), IsNilpotent x ↔ ¬ IsUnit x :=
      Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨IsNilpotent.not_isUnit, fun n => nil j fun u => n (u.map _)⟩
    obtain ⟨_, l⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (A ⧸ maximalIdeal A ^ (j + 1))).out 1 3).2 k
    exact ⟨l, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero, nil j m⟩
  exact ⟨dp, st, fun j => ⟨fun i a => (nil_iff (st j.1) _).1 (nil _ (h.δ i a)), fun v i => (nil_iff (st j.1) _).1 (nil _ (h.η v i))⟩⟩

end ArtinAllFields.EF.Sh.FixedFieldPlaces
