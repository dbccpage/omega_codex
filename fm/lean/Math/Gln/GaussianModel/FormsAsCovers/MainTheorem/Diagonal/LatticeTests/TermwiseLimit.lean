import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations QuaternionForms RamanujanBound GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Model.Over

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ}

theorem mem_wide_of_units {Y : X.Over} (c : IsConvex D) {s}
    (h : ∀ t > (0 : ℝ), ∃ τ ∈ Y.wideSec (t • X.first), IsUnit τ ∧ s * τ ∈ Y.wideSec (D + t • X.first)) : s ∈ Y.wideSec D := by
  obtain ⟨a, rfl⟩ := mk₃_surjective s
  refine (mem_wideSec c).2 ⟨a, rfl, nearby_of_fractions c fun U u V v ε p => ?_⟩
  obtain ⟨t, pos, u, v⟩ := (eventually_mem_nhdsWithin.and ((eventually_mem_nearby (zero_mem (convex P).Convex) X.isConvex_first u).and
    (eventually_mem_nearby c X.isConvex_first v))).exists
  obtain ⟨τ, m, unit, n⟩ := h t pos
  have k := (X.isBig_first.smul pos).convex
  obtain ⟨⟨σ, rfl, x⟩, β, e, y⟩ := And.intro ((mem_wideSec k).1 m) ((mem_wideSec (Divisors.add_mem c k)).1 n)
  obtain ⟨r, i⟩ := mk₃_surjective.exists.1 unit.exists_right_inv
  rw [zero_add] at u
  filter_upwards [x u, y v, ((mk₃_eq_iff (a := σ * r) (b := 1)).1 (by rw [map_mul, i, map_one])).eventually_le_const p,
    ((mk₃_eq_iff (a := a) (b := β * r)).1 (by rw [map_mul, e, mul_assoc, i, mul_one])).eventually_le_const p] with q u v a b
  exact ⟨_, u, _, v, _, a, .inl b⟩

theorem norm_op {F F' : Type} [OpField F] [OpField F'] (f : F →ₒ F') (z) : ‖f z‖ = ‖z‖ := f.rank_map z

theorem op_move {F F' : Type} [OpField F] [OpField F'] (f : F →ₒ F') (J z) : f (move J z) = move J (f z) := map_move J f (map_smul f) z

theorem central_map {F F' : Type} [OpField F] [OpField F'] (f : F →ₒ F') {z} (m : z ∈ Subring.center F) : f z ∈ Subring.center F' := Subring.mem_center_iff.2 fun _ =>
  (Apart.commute (.of_fixed fun g => (map_smul f g z).symm.trans (congrArg f (Near.Lift.fixed_of_central m g)))).symm

variable (X) in
def spread : X.self.Ring →+* X.self.flat.Ring := (UltraPower.map late X.self.flat.change.hom).toRingHom.compLeft ℕ

theorem termwise_fn (s) : termwise X (X.self.fn s) = X.self.flat.fn (spread X s) := UltraPower.map_mk ..

theorem spread_chart {n Q s} (m : s ∈ (X.self.variety n).𝒜 Q) : UltraPower.map late X.self.flat.change.hom s ∈ (X.self.flat.variety n).𝒜 Q :=
  Powers.BaseChange.mem (X := (X.self.variety n).toPads) (Y := (X.self.flat.variety n).toPads) ⟨X.self.flat.change.hom, X.self.flat.change.const, fun _ => rfl, rfl, rfl,
    fun D i => ((X.chart n).pad_map (K := X.k) _ D i).trans (congrArg _ (((X.chart n).pad_map (K := X.k) (K' := X.k) (.id _) D i).trans (Set.image_id _)).symm),
    X.self.flat.change.excess⟩ (X.self.variety n).axioms m

theorem fn_mem {s} (m : s ∈ X.self.all.sec D) : X.self.fn s ∈ secs X D := by
  have exact {D Q} (q : X.Near D Q) {s : X.self.Ring} (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : termwise X (X.self.fn s) ∈ X.self.wideSec D :=
    termwise_fn s ▸ fn_mem_wideSec ((Tests.Tower.mem_sec (T := X.self.flat.tower) q).2 (.of_mem fun n => spread_chart (m n)))
  obtain rfl | ⟨V, Q, q, l, m⟩ := m
  · simp
  refine sections_mono₂ l (mem_wide_of_units q.1 fun t p => ?_)
  have big := X.isBig_first.smul p
  obtain ⟨N, n⟩ := X.exists_near big.convex
  obtain ⟨τ, a, b, u⟩ := exists_terms q n big.pos ((Tests.Tower.mem_sec (T := X.self.tower) q).2 m)
  exact ⟨_, exact n a, u.map _, by simpa only [map_mul] using! exact (q.add n) b⟩

open Tests FormsAsCovers.Tests.Sec Finset Model in
theorem exists_params_over {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] (X : Variety K E d) {C} (sub : C ≤ constants X) {t : ℝ → C}
    (many : Pairwise fun x y => IsUnit (t x - t y)) {L} (l : IsPolytope L) {s : Finset E} (le : ∀ φ ∈ s, ∀ G : Val E, G φ ≤ L G) (ge : ∀ G : Val E, ∃ φ ∈ s, L G ≤ G φ) :
    ∃ x, IsParams X L x ∧ ∀ i, x i ∈ Submodule.span C (cenUnit X '' s) := by
  have : Countable E := have := X.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {Q : Val E → ℝ // IsPolytope Q} := Function.Surjective.countable
    (f := fun s : {s : Finset E // s.Nonempty} => ⟨_, s.1, s.2, rfl⟩) fun ⟨_, s, h, e⟩ => ⟨⟨s, h⟩, Subtype.ext e.symm⟩
  let : LinearOrder s := .lift' _ s.equivFin.injective
  have mem {f} (m : f ∈ Submodule.span C (cenUnit X '' s)) : f.1 ∈ X.𝒜 L := Submodule.span_induction (p := fun f _ => f.1 ∈ X.𝒜 L)
    (by rintro _ ⟨φ, m, rfl⟩; exact X.unit_mem (le φ m)) (X.𝒜 L).zero_mem (fun _ _ _ _ => (X.𝒜 L).add_mem) (fun c _ _ h => zero_add L ▸ X.mul_mem (let ⟨a, e⟩ := sub c.2; Set.mem_of_eq_of_mem e.symm (X.const_mem a)) h) m
  refine (exists_parameters (u := fun φ : s => cenUnit X φ) (V := .span _ (cenUnit X '' s)) (N := fun (Q : {Q // IsPolytope Q}) a => X.Γ (Q.1 + a • L)) many Rk
    (fun _ _ => le_of_Rk X) (fun _ _ => X.fg_Γ _) (fun _ _ => Rk_ne_top (X.fg_Γ _) _) (fun Q f m a v h => X.Γ_mono (le_of_eq (by module)) (mem m _ v h))
    (fun φ => Submodule.subset_span ⟨_, φ.2, rfl⟩) (fun Q a _ c m z => ?_) fun Q => fwdDiff_vol X Q.2 l).imp
    fun x h => ⟨⟨fun i => mem (h.1 i), fun q => h.2 ⟨_, q⟩⟩, h.1⟩
  have e (T : Finset s) : 0 + (Q.1 + a • L) + ∑ _ ∈ T, L = Q.1 + (a + #T) • L := by rw [sum_const]; module
  obtain ⟨b, k, rfl⟩ := (exactFrom X).koszul (cenUnit X) (fun φ P _ v m => X.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := fun φ : s => φ.1) (fun _ => l)
    (fun φ => le φ φ.2) (by simpa using ge) (Q.2.add (l.nsmul a)) (c := c) (fun T => e T ▸ m T) (funext z)
  exact ⟨b, fun T => X.Γ_mono (e T).le (k T), by simp⟩


open Tests FormsAsCovers.Tests.Sec Model in
variable (X) in
theorem exists_spread (c : IsConvex D) : ∃ y, X.self.flat.all.IsChart D y ∧ ∀ i, (y i).1 ∈ X.self.flat.all.sec D ∧ ∃ z ∈ X.self.all.sec D, spread X z = y i := by
  obtain ⟨Q, q⟩ := X.exists_near c
  have (n : ℕ) : ∃ y, IsParams (X.self.flat.variety n) (Q n) y ∧ ∀ i, ∃ z ∈ (X.self.variety n).𝒜 (Q n), UltraPower.map late X.self.flat.change.hom z = (y i).1 := by
    let J : constants (X.self.variety n) →+* Cen (X.self.flat.variety n) :=
      ((UltraPower.map late X.self.flat.change.hom).toRingHom.restrict _ (Subring.center _) fun _ => central_map _).comp (constants _).subtype
    obtain ⟨⟨s, hs, e⟩, t, many⟩ := And.intro (q.2 n) (exists_constants (X.self.variety n))
    have le φ (m : φ ∈ s) (G : Val _) : G φ ≤ Q n G := e ▸ Finset.le_sup' G m
    refine (exists_params_over (X.self.flat.variety n) (C := J.range) (t := J.rangeRestrict ∘ t) ?_ (fun x y h => by simpa using (many h).map J.rangeRestrict) (q.2 n) le
      fun G => (Finset.le_sup'_iff hs).1 (congrFun e G).le).imp fun y => .imp_right fun h i => Submodule.span_induction
        (p := fun (f : Cen (X.self.flat.variety n)) _ => ∃ z ∈ (X.self.variety n).𝒜 (Q n), UltraPower.map late X.self.flat.change.hom z = f.1) ?_ ⟨0, zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, (map_add ..).trans congr($x + $y)⟩) ?_ (h i)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, e⟩ := c.2
      obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
      refine ⟨UltraPower.mk late (X.self.flat.change.j ∘ a), .trans ?_ (congrArg (UltraPower.map late X.self.flat.change.hom) e)⟩
      exact (UltraPower.map_mk ..).trans ((congrArg _ (UltraPower.map_mk ..)).trans
        ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => X.self.flat.change.const _)))).symm
    · rintro _ ⟨φ, m, rfl⟩; exact ⟨_, (X.self.variety n).unit_mem (le φ m), UltraPower.map_mk ..⟩
    rintro ⟨_, c, rfl⟩ f - ⟨z, m, e⟩
    obtain ⟨a, k⟩ := c.2
    exact ⟨c.1.1 * z, zero_add (Q n) ▸ (X.self.variety n).mul_mem (Set.mem_of_eq_of_mem k.symm ((X.self.variety n).const_mem a)) m, (map_mul ..).trans (congrArg _ e)⟩
  choose y h z m e using this
  exact ⟨_, ⟨Q, y, q, h, rfl⟩, fun i => ⟨(Tower.mem_sec (T := X.self.flat.tower) q).2 (.of_mem (h · |>.mem i)), _,
    (Tower.mem_sec (T := X.self.tower) q).2 (.of_mem (m · i)), funext (e · i)⟩⟩

variable (X) in
abbrev termMap (H : (convex P).Convex) : X.self.all.Map X.self.wide H H := ⟨.id _, (termwise X).toRingHom.comp X.self.fn, fn_mem⟩

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
