import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ProPCompletion
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology MC Gal
open ArtinAllFields.EF.Companions₂ (Torus Retr CyclotomicRetraction mods)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
local notation "𝐙" => Multiplicative ℤ_[p]

theorem finite_lines [PComplete p A] [IsDomain A] [IsNoetherianRing A] {θ : Iwasawa A (𝐙 × 𝐙)} (ne : θ ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, push A (.snd 𝐙 𝐙 ^ n * .fst 𝐙 𝐙 : 𝐙 × 𝐙 →ₜ* 𝐙) θ ≠ 0 := by
  let g (n : ℕ) (c : ℤ_[p]) : 𝐙 × 𝐙 := (.ofAdd (-(n * c)), .ofAdd c)
  let π (n : ℕ) : 𝐙 × 𝐙 →ₜ* 𝐙 := .snd 𝐙 𝐙 ^ n * .fst 𝐙 𝐙
  have hπ (n x) : π n x = 1 ↔ n * x.2.toAdd + x.1.toAdd = 0 := by rw [← toAdd_eq_zero]; simp [π, -toAdd_eq_zero]
  have dvd (n x) (h : push A (π n) x = 0) : of A (g n 1) - 1 ∣ x := by
    refine Ideal.mem_span_singleton.1 ((augIdeal_le (s := {g n 1})).2 (by simp) (mem_augIdeal_iff.2 fun U m => (push_eq_zero_iff _ _).1 h U fun y e => ?_))
    rw [show y = g n y.2.toAdd from Prod.ext (eq_neg_of_add_eq_zero_right ((hπ _ _).1 e)) rfl]
    refine PadicInt.denseRange_natCast.induction_on (p := fun c => g n c ∈ U) _ (U.isClosed.preimage (f := g n) ((continuous_const.mul continuous_id).neg.prodMk (continuous_id (X := ℤ_[p])))) fun k => ?_
    convert pow_mem (S := U) (m rfl) k using 1
    simp only [g, Prod.pow_mk, ← ofAdd_nsmul]; simp [mul_comm]
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (.span {θ})).biUnion (t := fun Q => {n | Q ≤ RingHom.ker (push A (π n))})
    fun Q h => Set.Subsingleton.finite fun n a m b => ?_).subset fun n h => ?_
  · obtain ⟨k, y, nd, e⟩ := WfDvdMonoid.max_power_factor' (x := of A (g n 1) - 1) ne fun u => (u.map (push A (π n))).ne_zero (by
      rw [map_sub, push_of, (hπ _ _).2 (add_neg_cancel _)]; simp)
    have := b (h.1.1.mem_of_pow_mem k ((h.1.1.mem_or_mem (e ▸ h.1.2 (Ideal.mem_span_singleton_self θ))).resolve_right fun m => nd (dvd _ _ (a m))))
    rw [RingHom.mem_ker, map_sub, push_of, map_one, sub_eq_zero, map_eq_one_iff _ of_injective, hπ] at this
    symm; simpa [g, add_neg_eq_zero] using this
  · have := RingHom.ker_isPrime (push A (π n))
    obtain ⟨Q, a, b⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (RingHom.ker (push A (π n))) (x := θ)).2 (not_not.1 h))
    exact Set.mem_biUnion a b

theorem tendsto_pow (g : G) : Tendsto (fun n : ℕ => g ^ p ^ n) atTop (𝓝 1) := fun s h => by
  obtain ⟨U, l⟩ := IsFiniteZpModule.exists_openSubgroup h
  obtain ⟨n, m⟩ := IsFiniteZpModule.exists_pow_mem U
  exact eventually_atTop.2 ⟨n, fun k h => l (by beta_reduce; rw [← pow_sub_mul_pow p h, pow_mul]; exact m _)⟩

section
variable [IsLocalRing A] [PComplete p A] [IsMulTorsionFree G] {θ : Iwasawa A H}
include p

theorem prim_iff (φ : H →ₜ* G) : IsPrimitive (push A φ θ) ↔ push _ φ (mapCoeff H (residue A) θ) ≠ 0 := by
  have := charP_residueField A hp.1
  rw [IsPrimitive, isNilpotent_iff_eq_zero, push_mapCoeff]

theorem prim_line (a b : H →ₜ* 𝐙) (h : IsPrimitive (push A a θ) ∨ IsPrimitive (push A b θ)) : ∀ᶠ n : ℕ in cofinite, IsPrimitive (push A (b ^ n * a) θ) := by
  have := charP_residueField A hp.1
  refine (finite_lines ((prim_iff (θ := θ) (a.prod b)).1 ?_)).mono fun n h => (prim_iff _).2 ?_
  · exact h.elim (fun h => .of_push (.fst _ _) (by rwa [push_push])) fun h => .of_push (.snd _ _) (by rwa [push_push])
  · rw [push_push] at h; convert h using 3; ext; simp

theorem isOpen_prim {X : Type} [TopologicalSpace X] (φ : X → H →ₜ* G) (c : ∀ g, Continuous (φ · g)) : IsOpen {x | IsPrimitive (push A (φ x) θ)} := by
  simp only [prim_iff (p := p)]
  generalize mapCoeff H (residue A) θ = μ
  refine isOpen_iff_mem_nhds.2 fun x h => ?_
  obtain ⟨V, ne⟩ := not_forall.1 (mt Iwasawa.ext h)
  obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := H)
  let q : G →ₜ* G ⧸ V.toSubgroup := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  filter_upwards [s.eventually_all.2 fun g _ => ((IsLocallyConstant.iff_continuous _).2 (q.continuous.comp (c g))).eventually_eq x] with y e z
  replace e : ∀ g, (φ y g : G ⧸ V.toSubgroup) = φ x g := congrFun ((q.comp (φ y)).continuous.ext_on d (q.comp (φ x)).continuous
    (MonoidHom.eqOn_closure (f := (q.comp (φ y)).toMonoidHom) (g := (q.comp (φ x)).toMonoidHom) e))
  refine ne ?_
  let U := V.comap (φ x).toMonoidHom (φ x).continuous ⊓ V.comap (φ y).toMonoidHom (φ y).continuous
  rw [← z, proj_push (φ x) U V fun _ m => m.1, proj_push (φ y) U V fun _ m => m.2]
  induction proj U μ using Level.induction with
  | single g a => exact (levelMap_single ..).trans ((levelMap_single ..).trans (by rw [e])).symm
  | add x y a b => simp only [map_add, a, b]
end

variable {E : ImagQuad p} {B : Base p} {F : Fld E} {X S T T' : F.Lev}

theorem tame_iff {γ : T.LevelClassGroup →ₜ* 𝐙} : Tame X.set X.set γ ↔ (fun g => (γ (T.toCl g)).toAdd) ∈ Annihilation.Tm X X T :=
  ⟨fun h => ⟨C.Lev.isHom_dir γ, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

def low (l : S ≤ T) : T.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le_rfl l
theorem low_toCl (l : S ≤ T) (g) : low l (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))

section
variable [B.Over F.G] {t : Bool} {ι R R' : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R']
  {j : Blk.Unr p →+* R} {x : MatRep F.G ι R} {φ : T.LevelClassGroup →ₜ* G}

theorem small_one (ne : (tames T).Nonempty) : MC.Small T (1 : MatRep F.G ι R) := ⟨.one (PComplete.mem_maximalIdeal p R), by simp, ne⟩

theorem prim_map (h : MC.Small T x) (f : R →+* R') [IsLocalHom f] :
    IsPrimitive (push _ φ (Xi B t j x T)) ↔ IsPrimitive (push _ φ (Xi B t (f.comp j) (x.map f) T)) := by
  obtain ⟨b, hb, H⟩ := Xi_map B t j h le_rfl f
  obtain ⟨u, hu, e⟩ := H T le_rfl
  rw [← isPrimitive_mapCoeff (𝕆.map f), ← push_mapCoeff, ← measureRingMap, e, map_mul, isPrimitive_mul]
  exact and_iff_right (.of_isUnit (((hu.map _).mul (hb.map _)).map _))

theorem prim_rep (pr : IsPrimitive (push _ φ (Xi B t j (1 : MatRep F.G Unit R) T))) (i : R →+* R') [IsLocalHom i] {x : MatRep F.G ι R'} (h : MC.Small T x) :
    IsPrimitive (push _ φ (Xi B t (i.comp j) x T)) := by
  obtain ⟨k, _, _, _, f, _, one⟩ : ∃ (k : Type) (_ : CommRing k) (_ : IsCNL k) (_ : PComplete p k) (f : R' →+* k), IsLocalHom f ∧ ∀ g, x.map f g = 1 :=
    have := isCNL_of_surjective_of_nontrivial _ (residue_surjective (R := R'))
    ⟨_, _, this, .of_mem (maximalIdeal _) (map_natCast (residue R') p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p R')), residue R', inferInstance,
      fun g => Matrix.ext (Det.residue_one h g)⟩
  rw [prim_map (small_one h.3) (f.comp i), show MatRep.map (1 : MatRep F.G Unit R) (f.comp i) = 1 by ext; simp, RingHom.comp_assoc] at pr
  obtain ⟨b, -, H⟩ := Xi_prod B t (f.comp (i.comp j)) (h.map f) le_rfl (fun _ => 1)
    (fun _ => by convert small_one (ι := Unit) (R := k) h.3; ext; simp [MatRep.ofChar]) (fun _ _ g _ => ⟨one g, fun _ => rfl⟩)
    fun g => by rw [one, Matrix.charpoly_one]; simp
  obtain ⟨u, -, e⟩ := H T le_rfl
  rw [show T.desc (1 : F.G →* kˣ) = 1 from MonoidHom.ext fun c => by rw [← T.toCl_out c, T.desc_toCl fun _ _ => rfl]; rfl, Det.tw_one, RingHom.id_apply] at e
  have := Finset.prod_induction (s := .univ) _ IsPrimitive (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun (_ : ι) _ => pr
  rw [← map_prod, e, map_mul, isPrimitive_mul] at this
  exact (prim_map h f).2 this.2

theorem prim_up (h : MC.Small T x) (pr : IsPrimitive (push _ φ (Xi B t j x T))) (l : T ≤ T')
    (k : ∀ v ∈ T'.primes \ T.primes, ¬ IsOfFinOrder (φ (T.toCl (frob v)))) : IsPrimitive (push _ (φ.comp (low l)) (Xi B t j x T')) := by
  obtain ⟨u, hu, (e : push _ (low l) (Xi B t j x T') = _)⟩ := Xi_down B t j h l
  rw [← push_push, e, map_mul, map_mul, isPrimitive_mul, isPrimitive_mul, euler, eul, map_prod, map_prod]
  refine ⟨Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun v m => ?_, .of_isUnit ((hu.map _).map _), pr⟩
  convert Det.primitive_det h (φ.comp T.toCl).toMonoidHom (g := frob v) fun _ => k v m using 1
  rw [inc, push_mapCoeff, AlgHom.map_det, map_sub, map_one]
  exact congrArg (fun M => inc R G (Matrix.det (1 - M))) (Matrix.ext fun i k => by simp [Det.universalTwist_apply, Det.taut])

variable (B t j) in
theorem eventually_exists_tame_isPrimitive_xi (l : X ≤ S) (fx : ∀ w ∈ X, w.IsFixed) : ∀ᶠ T in mods X S, (tames T).Nonempty ∧
    ∃ γ : T.LevelClassGroup →ₜ* 𝐙, Tame X.set X.set γ ∧ IsPrimitive (push _ γ (Xi B t j (1 : MatRep F.G Unit R) T)) := fun S' d => by
  replace l := (sup_le l l).trans d.le
  obtain ⟨T₁, v₁, δ, m, z, ⟨w, n, i⟩, z0⟩ := Annihilation.exists_first l
  have ne {T} (l : T₁ ≤ T) : (tames T).Nonempty := ⟨w, l (not_not.1 fun n => z0 (m.1.unr w n z i)), fun h => n (S'.isLevel.2 h)⟩
  obtain ⟨T₀, v₀, h⟩ := exists_primitive B t j (small_one (ι := Unit) (ne le_rfl)) (l.trans (Annihilation.deepLE_of_isVisibleExtension v₁).le) fx
  refine ⟨T₀, Annihilation.deep_trans d (Annihilation.deepLE_of_isVisibleExtension (v₁.trans v₀)), v₁.trans v₀, fun T v => ⟨ne (Annihilation.deepLE_of_isVisibleExtension (v₀.trans v)).le, ?_⟩⟩
  induction v with
  | refl => exact h
  | @tail T T' v s h =>
    have le := (Annihilation.deepLE_of_isVisibleExtension (v₀.trans v)).le
    obtain ⟨γ, tm, h⟩ := h
    obtain ⟨_, tm, ⟨γ, rfl, h⟩, b⟩ := Annihilation.exists_generic (M := Annihilation.Tm X X T)
      (fun f => ∃ γ : T.LevelClassGroup →ₜ* 𝐙, f = (fun g => (γ (T.toCl g)).toAdd) ∧ IsPrimitive (push _ γ (Xi B t j (1 : MatRep F.G Unit R) T)))
      (by
        rintro _ - δ m ⟨γ, rfl, h⟩
        obtain ⟨δ, rfl⟩ := Annihilation.exists_cl m.1
        exact (prim_line γ δ (.inl h)).mono fun n h => ⟨_, funext fun g => by simp, h⟩)
      ⟨_, tame_iff.1 tm, γ, rfl, h⟩ (T'.primes \ T.primes) frob fun v hv => by
        by_contra! H
        exact z0 (congrFun ((Annihilation.tameKer_top.1 ((s.2 v hv).2 (Annihilation.mem_tameKer.2 H))).le (Annihilation.tm_le_tm_of_le le m)) z)
    exact ⟨γ.comp (low s.1.le), tame_iff.2 (by simpa only [ContinuousMonoidHom.coe_comp, Function.comp, low_toCl] using Annihilation.tm_le_tm_of_le s.1.le tm),
      prim_up (small_one (ne le)) h _ fun v m f => b v m f.eq_one'⟩
end

variable {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}

def move (r : CyclotomicRetraction 𝒯 X S T) (b : T.LevelClassGroup →ₜ* 𝒯.G) (h : ∀ w ∈ X, ∀ g : F.G, ↑g ∈ w.D → b (T.toCl g) = 1) (d : ∀ g, 𝒯.d (b g) = 1) : CyclotomicRetraction 𝒯 X S T :=
  ⟨⟨b * r.1.φ, fun g => (mul_eq_right.2 (h _ (X.isLevel.2 (B.place_mem _)) _ (Annihilation.loc_mem_D u g))).trans (r.1.here g),
    fun w m g k => (mul_eq_right.2 (h w m.1 g k)).trans (r.1.away.1 w m g k), nofun⟩, fun g => by simp [d, r.2]⟩

theorem continuous_φ (g) : Continuous fun r : CyclotomicRetraction 𝒯 X S T => r.1.φ g :=
  (continuous_apply g).comp ((continuous_induced_dom (f := fun r : Retr 𝒯 X T => ⇑r.φ)).comp continuous_subtype_val)

theorem hom_lin (f : 𝐙 →* 𝐙) (c : 𝐙) : (f c).toAdd = c.toAdd * (f (.ofAdd 1)).toAdd :=
  PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => (f (.ofAdd c)).toAdd = c * _) c.toAdd (isClosed_eq (IsFiniteZpModule.continuous f) (by fun_prop))
    fun n => by rw [← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, map_pow]; rfl

theorem exists_zpow (g : G) : ∃ i : 𝐙 →ₜ* G, ∀ (f : G →* 𝐙) (c), (f (i c)).toAdd = c.toAdd * (f g).toAdd :=
  by obtain ⟨i, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g; exact ⟨i, fun f => hom_lin (f.comp i.toMonoidHom)⟩

variable (𝒯) in
theorem exists_ker (two : 2 ≤ Module.finrank ℚ_[p] u.K) : ∃ (w : 𝒯.G) (ℓ : 𝒯.G →* 𝐙), 𝒯.d w = 1 ∧ ℓ w ≠ 1 := by
  have de (l : u.K.fixingSubgroup →ₜ* 𝐙) : ∃ ℓ : 𝒯.G →* 𝐙, ∀ g, ℓ (𝒯.π g) = l g :=
    ⟨𝒯.π.toMonoidHom.liftOfSurjective 𝒯.onto ⟨l.toMonoidHom, fun g h => 𝒯.ker g h l⟩, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  choose ℓ e using de
  obtain ⟨γ, δ, π, ρ, a, -, b, c⟩ := C.Rec.ClassFieldTheory₂.exists_two _ two
  by_cases h : 𝒯.d (𝒯.π γ) = 1
  · exact ⟨_, ℓ π, h, by simp [e, a]⟩
  choose pw hw using exists_zpow (G := 𝒯.G)
  refine ⟨pw (𝒯.π δ) (𝒯.d (𝒯.π γ)) / pw (𝒯.π γ) (𝒯.d (𝒯.π δ)), ℓ ρ, ?_, ?_⟩
  · rw [← toAdd_eq_zero, map_div, toAdd_div, hw, hw, mul_comm, sub_self]
  · rw [Ne, ← toAdd_eq_zero, map_div, toAdd_div, hw, hw]; simpa [e, b, c] using h

theorem residual_prim [IsLocalRing A] [PComplete p A] (two : 2 ≤ Module.finrank ℚ_[p] u.K) {θ : Iwasawa A T.LevelClassGroup} {γ : T.LevelClassGroup →ₜ* 𝐙} (tm : Tame X.set X.set γ)
    (h : IsPrimitive (push A γ θ)) : ∀ᶠ r : CyclotomicRetraction 𝒯 X S T in residual _, IsPrimitive (push A r.1.φ θ) := by
  refine residual_of_dense_open (isOpen_prim _ continuous_φ) fun r => ?_
  obtain ⟨w, ℓ, d, ne⟩ := exists_ker 𝒯 two
  obtain ⟨i, hi⟩ := exists_zpow w
  have di (c) : 𝒯.d (i c) = 1 := toAdd_eq_zero.1 (by rw [hi, d]; exact mul_zero _)
  let l : 𝒯.G →ₜ* 𝐙 := ⟨ℓ, IsFiniteZpModule.continuous _⟩
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => move r (i.comp γ ^ p ^ n) (fun w m g k => by simp [tm.1 w m g k]) (by simp [di])) ?_ ?_
  · rw [tendsto_subtype_rng, (IsInducing.induced fun r : Retr 𝒯 X T => ⇑r.φ).tendsto_nhds_iff, tendsto_pi_nhds]
    exact fun g => by simpa [move] using (tendsto_pow (i (γ g))).mul_const (r.1.φ g)
  have := prim_line (θ := θ) (l.comp r.1.φ) ((l.comp i).comp γ) <| .inr <| by
    rw [prim_iff] at h ⊢
    rwa [← push_push, map_ne_zero_iff _ (push_injective (φ := l.comp i) fun a b e => mul_right_cancel₀ (M₀ := ℤ_[p]) ne ((hi ℓ a).symm.trans (Eq.trans e (hi ℓ b))))]
  rw [Nat.cofinite_eq_atTop] at this
  refine ((tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt).eventually this).mono fun n h => IsPrimitive.of_push l ?_
  rw [push_push]; convert h using 3; ext; simp [move]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
