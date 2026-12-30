import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.GroupTheory
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open ArtinSoluble Gal Filter EisensteinLadder
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev)

theorem eps_pKer {g : F.G} (h : ↑g ∈ pKer S) : g ∈ F.ε.ker := S.has_ε g ((QuotientGroup.eq_one_iff g).1 (toCl_pKer h))
theorem off_pKer {g : F.G} (h : g ∈ inertiaOff F.G S.set) : ↑g ∈ pKer S := let ⟨_, a, b⟩ := h; inertia_le_pKer a ⟨b, g.2⟩

def closedGroup (H : Submonoid F.G) (c : IsClosed (H : Set F.G)) : Subgroup F.G := ⟨H, fun {g} m =>
  closure_minimal (Set.range_subset_iff.2 (H.pow_mem m)) c ((closure_range_zpow_eq_pow g).le (subset_closure ⟨-1, zpow_neg_one g⟩))⟩

theorem mem_of_gens {s : Set F.G} (gen : Rep.Gens p s) (N : Subgroup F.G) (cl : IsClosed (N : Set F.G)) (le : s ⊆ N) (k : ∀ g : F.G, ↑g ∈ pKer S → g ∈ N) (g) : g ∈ N := by
  let ι := {U // IsGalPExt p F.G U ∧ UnramOutside F.G U S.set}
  have : Nonempty ι := ⟨⟨F.G, .refl F.K.isOpen, fun _ _ => inf_le_right⟩⟩
  let Z (U : ι) := {a : F.G | a ∈ N ∧ a.1⁻¹ * g ∈ U.1}
  have c (U) : IsClosed (Z U) := cl.inter ((U.1.isClosed_of_isOpen U.2.1.isOpen).preimage (f := fun a : F.G => a.1⁻¹ * g) (by fun_prop))
  have dir : Directed (· ⊇ ·) Z := by
    rintro ⟨U, ⟨o, l, c, k, e⟩, u⟩ ⟨U', ⟨o', l', c', k', e'⟩, u'⟩
    refine ⟨⟨U ⊓ U', ⟨o.inter o', inf_le_left.trans l, fun a m b m' => ⟨c a m b m'.1, c' a m b m'.2⟩, k + k', fun a m => ?_⟩,
      fun w m => le_inf (u w m) (u' w m)⟩, fun _ m => ⟨m.1, m.2.1⟩, fun _ m => ⟨m.1, m.2.2⟩⟩
    rw [pow_add, pow_mul]; exact ⟨U.pow_mem (e a m) _, e' _ (pow_mem m _)⟩
  have ne : ∀ U, (Z U).Nonempty := by
    rintro ⟨U, h, u⟩
    have : (U.subgroupOf F.G).Normal := ⟨fun a m b => h.conj_mem b b.2 a m⟩
    have k : F.G ≤ (N ⊔ U.subgroupOf F.G).map F.G.subtype := by_contra fun n => by
      refine (FieldTowers₂.exists_class h le_rfl (fun a m => ?_) n).elim fun f ⟨a, c, z, g, ne⟩ => ne (gen f a c (fun g m => z g ⟨g, Subgroup.mem_sup_left (le m), rfl⟩) g)
      exact ⟨⟨a, h.le m⟩, Subgroup.mem_sup_right m, rfl⟩
    obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup_of_normal_right.1 ((Subgroup.mem_map_iff_mem F.G.subtype_injective (x := g)).1 (k g.2))
    exact ⟨a, ha, by rwa [eq_inv_mul_iff_mul_eq.2 e] at hb⟩
  obtain ⟨a, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z dir ne (fun U => (c U).isCompact) c
  rw [Set.mem_iInter] at m
  simpa using mul_mem (m this.some).1 (k (a⁻¹ * g) (Subgroup.mem_sInf.2 fun U h => (m ⟨U, h⟩).2))

theorem closed_val {s : Set F.ε.ker} (c : IsClosed s) : IsClosed (Subtype.val '' s) :=
  (show IsClosed (F.ε.ker : Set F.G) from isClosed_eq ((eps p).continuous.comp continuous_subtype_val) continuous_const).isClosedMap_subtype_val _ c

theorem gens_ker : ∃ (γ : F.G) (s : Set F.ε.ker), s.Finite ∧ ∀ (T : F.Lev) (H : Submonoid F.ε.ker), IsClosed (H : Set F.ε.ker) → s ⊆ H →
    (∀ g, g.1.1 ∈ pKer T → g ∈ H) → (∀ g, g.1 ∈ inertiaOff F.G S.set → g ∈ H) → (∀ g ∈ H, MulAut.conjNormal γ g ∈ H) → ∀ g, g ∈ H := by
  obtain ⟨c, h, sj, -, k, -⟩ := F.exists_cyc
  obtain ⟨m : FieldTowers₂.IsAdd c, cc, -⟩ := S.mem_homs_padic.1 (h _)
  obtain ⟨γ, e⟩ := sj 1
  let Z := (Submonoid.powers γ).topologicalClosure
  have cZ : IsCompact (Z : Set F.G) := isClosed_closure.isCompact
  have ex (g : F.G) : ∃ x : F.ε.ker, ∃ z ∈ Z, x * z = g := by
    obtain ⟨z, a, b⟩ : c g ∈ c '' Z := PadicInt.denseRange_natCast.induction_on (c g) (cZ.image cc).isClosed fun j =>
      ⟨γ ^ j, subset_closure ⟨j, rfl⟩, by simp [m.pow, e]⟩
    exact ⟨⟨g * z⁻¹, (k _).1 (by rw [m, m.inv, b, add_neg_cancel])⟩, z, a, by simp⟩
  choose x hx using ex
  obtain ⟨s, _, gen⟩ := Rep.gens_lev S
  refine ⟨γ, x '' s, s.toFinite.image _, fun T H cl le pk off st g => ?_⟩
  let N := H.map F.ε.ker.subtype
  have cN : IsClosed (N : Set F.G) := closed_val cl
  have conj {a} (m : a ∈ N) : (Z : Set F.G) ⊆ (fun z => z * a * z⁻¹) ⁻¹' N := closure_minimal (by
    rintro _ ⟨j, rfl⟩
    induction j with
    | zero => simpa
    | succ j ih => obtain ⟨y, m, e : y.1 = _⟩ := ih; exact ⟨_, st y m, by simp [e, pow_succ', mul_assoc]⟩) (cN.preimage (by fun_prop))
  have inl {g} (m : g ∈ H) : g.1 ∈ (N * Z : Set F.G) := ⟨g, ⟨g, m, rfl⟩, 1, Z.one_mem, mul_one _⟩
  have cl := (cN.isCompact.mul cZ).isClosed
  obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, eq : a * z = _⟩ := mem_of_gens T gen (closedGroup ⟨⟨N * Z, by
    rintro _ _ ⟨a, ha, z, hz, rfl⟩ ⟨b, hb, w, hw, rfl⟩
    exact ⟨_, N.mul_mem ha (conj hb hz), _, Z.mul_mem hz hw, by simp [mul_assoc]⟩⟩, inl H.one_mem⟩ cl) cl
    (Set.union_subset (fun g m => ⟨_, ⟨x g, le ⟨g, m, rfl⟩, rfl⟩, hx g⟩) fun g m => inl (off ⟨g, eps_pKer S (off_pKer S m)⟩ m))
    (fun g m => inl (pk ⟨g, eps_pKer T m⟩ m)) g
  replace eq : (a⁻¹ * g).1 = z := inv_mul_eq_iff_eq_mul.2 eq.symm
  refine mul_inv_cancel_left a g ▸ H.mul_mem ha (pk _ (Subgroup.mem_sInf.2 fun U hU => ?_))
  obtain ⟨r, pw⟩ := hU.1.pow_mem
  obtain ⟨_, ⟨u, v⟩, j, rfl⟩ := mem_closure_iff.1 hz _ ((hU.1.isOpen.preimage (f := fun a : F.G => a.1⁻¹ * z) (by fun_prop)).inter
    (((Qb.isLocallyConstant_toZModPow r).comp_continuous cc).isOpen_fiber 0)) (by simp [(k z).2 (eq ▸ (a⁻¹ * g).2)])
  obtain ⟨j, rfl⟩ : p ^ r ∣ j := (ZMod.natCast_eq_zero_iff _ _).1 (by simpa [m.pow, e] using v)
  rw [eq]; simpa [pow_mul'] using U.mul_mem (pw _ (γ ^ j).2) u

variable {R K M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K] [Algebra R K] [Fintype ι]

section
variable (u : R) (b : ι → F.ε.ker) (c : F.ε.ker → ι → R)
def rr (g : F.ε.ker) (f : F.ε.ker → M) : M := u • f g - ∑ i, c g i • f (b i)

theorem linearMap_auxCombination {N : Type} [AddCommGroup N] [Module R N] (l : M →ₗ[R] N) (g f) : l (rr u b c g f) = rr u b c g fun x => l (f x) := by simp [rr]

structure IsTr (τ : F.ε.ker → K) : Prop where
  cont : IsCont R τ
  conj : ∀ (x : F.G) g, τ (MulAut.conjNormal x g) = τ g
  ker : ∀ᶠ T : F.Lev in atTop, ∀ x : F.ε.ker, x.1.1 ∈ pKer T → ∀ g, τ (g * x) = τ g
  unr : ∀ x : F.ε.ker, x.1 ∈ inertiaOff F.G S.set → ∀ g, τ (g * x) = τ g
  sq : ∀ g h, (rr u b c g fun x => rr u b c h fun y => τ (x * y)) = 0

variable (K) in
def traces : Submodule K (F.ε.ker → K) where
  carrier := {τ | IsTr S u b c τ}
  zero_mem' := ⟨.const _, by simp, .of_forall (by simp), by simp, by simp [rr]⟩
  add_mem' x y := ⟨x.1.add y.1, by simp [x.2, y.2], (x.3.and y.3).mono fun _ h a m g => congrArg₂ (· + ·) (h.1 a m g) (h.2 a m g),
    fun a m => by simp [x.4 a m, y.4 a m], by
      have e g (f f' : F.ε.ker → K) : (rr u b c g fun x => f x + f' x) = rr u b c g f + rr u b c g f' := by simp only [rr, smul_add, Finset.sum_add_distrib]; abel
      simp [e, x.5, y.5]⟩
  smul_mem' r _ x := ⟨x.1.const_smul r, by simp [x.2], x.3.mono fun _ h a m g => congrArg (r • ·) (h a m g), fun a m => by simp [x.4 a m],
    fun g h => by have := congrArg (LinearMap.mulLeft R r) (x.5 g h); simp only [linearMap_auxCombination, map_zero] at this; exact this⟩

theorem traces_finite (hu : algebraMap R K u ≠ 0) (cl : ∀ τ : F.ε.ker → K, IsCont R τ → IsClosed {g | τ g = 0}) :
    ∃ X : Set F.ε.ker, X.Finite ∧ ∀ τ ∈ traces S K u b c, (∀ g ∈ X, τ g = 0) → τ = 0 := by
  obtain ⟨γ, s, fin, gen⟩ := gens_ker S
  obtain ⟨B, fB, one, hb⟩ : ∃ B : Set F.ε.ker, B.Finite ∧ 1 ∈ B ∧ ∀ i, b i ∈ B := ⟨_, (Set.finite_range b).insert 1, by simp⟩
  refine ⟨_, (fB.mul (fin.union (fB.image (MulAut.conjNormal γ).symm))).mul fB, fun τ h z => funext fun g => ?_⟩
  have z g m x hx y hy := z (x * g * y) (Set.mul_mem_mul (Set.mul_mem_mul hx m) hy)
  let H : Submonoid F.ε.ker := ⟨⟨{g | ∀ x ∈ B, ∀ y ∈ B, τ (x * g * y) = 0}, fun {g g'} a a' x hx y hy => by
    have e i j : τ (b i * b j) = 0 := by simpa using z 1 (.inr ⟨1, one, map_one _⟩) _ (hb i) _ (hb j)
    simpa [rr, ← mul_assoc, a x hx _ (hb _), a' _ (hb _) y hy, e, Algebra.smul_def, hu] using h.sq (x * g) (g' * y)⟩, z 1 (.inr ⟨1, one, map_one _⟩)⟩
  have van {g} (m : g ∈ H) : τ g = 0 := by simpa using m 1 one 1 one
  have cm (x y) : τ (x * y) = τ (y * x) := by simpa [MulAut.conjNormal_val, ← mul_assoc] using h.conj x.1 (y * x)
  have triv {a} (e : ∀ g, τ (g * a) = τ g) : a ∈ H := fun x hx y hy => by rw [cm, ← mul_assoc, e]; simpa using H.one_mem y hy x hx
  obtain ⟨T, k⟩ := have : Nonempty F.Lev := ⟨S⟩; h.ker.exists
  refine van (gen T H ?_ (fun g m => z g (.inl m)) (fun g m => triv (k g m)) (fun g m => triv (h.unr g m)) (fun g m x hx y hy => ?_) g)
  · show IsClosed {g | ∀ x ∈ B, ∀ y ∈ B, τ (x * g * y) = 0}
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun x _ => isClosed_biInter fun y _ => (cl τ h.cont).preimage (f := fun g => x * g * y) (by fun_prop)
  · simpa using (h.conj γ _).trans (van (H.mul_mem (H.mul_mem (z _ (.inr ⟨x, hx, rfl⟩)) m) (z _ (.inr ⟨y, hy, rfl⟩))))
end

theorem eps_deep {v : F.Prime} (d : Deep v) {g} (m : g ∈ Dec v) : g ∈ F.ε.ker := d.2 ⟨m, g.2⟩

theorem unr_of_tau {T : F.Lev} (τ : F.ε.ker → K) (cl : ∀ a, IsClosed {g | τ g = a}) (conj : ∀ (x : F.G) g, τ (MulAut.conjNormal x g) = τ g)
    (ker : ∀ x : F.ε.ker, x.1.1 ∈ pKer T → ∀ g, τ (g * x) = τ g) (H : ∀ v ∈ T.primes, v ∉ S.primes → Deep v ∧ ∀ m g, τ (g * ⟨tau v, m⟩) = τ g)
    (x : F.ε.ker) (m : x.1 ∈ inertiaOff F.G S.set) (g) : τ (g * x) = τ g := by
  obtain ⟨w, s, i⟩ := m
  by_cases t : w ∈ T; swap
  · exact ker x (off_pKer T ⟨w, t, i⟩) g
  obtain ⟨d, e⟩ := H _ (T.prime_mem_primes.2 t) (mt S.prime_mem_primes.1 s)
  let N : Subgroup F.ε.ker := ⟨⟨⟨{x | ∀ g, τ (g * x) = τ g}, fun a b g => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a g => (a _).symm.trans (by simp)⟩
  have c : IsClosed {x | ∀ g, τ (g * x) = τ g} := by
    rw [Set.setOf_forall]; exact isClosed_iInter fun g => (cl _).preimage (f := (g * ·)) (by fun_prop)
  have c : IsClosed ((N.map F.ε.ker.subtype).map F.G.subtype : Set (𝔾 p)) := F.K.isClosed.isClosedMap_subtype_val _ (closed_val c)
  let m : F.G := ⟨_, F.mover_mem w⟩
  have := d.marked.isTau.I_le (K := F.K) d.1 c ⟨_, ⟨_, e (eps_deep d (tau_mem d.not_wild)), rfl⟩, rfl⟩
    (x := F.G.subtype (F.ε.ker.subtype (MulAut.conjNormal m x))) (Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i, (m * x * m⁻¹).2⟩)
  rw [Subgroup.mem_map_iff_mem F.G.subtype_injective, Subgroup.mem_map_iff_mem F.ε.ker.subtype_injective] at this
  rw [← conj m, map_mul, this, conj]

theorem far_detects {D : Setting p} (A : D.Cls) (S : D.K.Lev) {u : R} (b : ι → D.K.ε.ker) (c) (hu : algebraMap R K u ≠ 0)
    (cl : ∀ τ : D.K.ε.ker → K, IsCont R τ → IsClosed {g | τ g = 0}) :
    ∀ᶠ T in far A, ∀ τ : _ → K, IsTr S u b c τ → (∀ v ∈ T.primes, Deep v → ∀ m, τ ⟨frob v, m⟩ = 0) → τ = 0 := by
  obtain ⟨X, fin, H⟩ := traces_finite S u b c hu cl
  have := fin.to_subtype
  let ev g : traces S K u b c →ₗ[K] K := .proj g ∘ₗ Submodule.subtype _
  have : FiniteDimensional K (traces S K u b c) := .of_injective (LinearMap.pi fun g : X => ev g)
    ((injective_iff_map_eq_zero _).2 fun τ e => Subtype.ext (H τ τ.2 fun g m => congrFun e ⟨g, m⟩))
  obtain ⟨W, hW, mn⟩ := wellFounded_lt.has_min {W : Submodule K (traces S K u b c) |
    ∀ᶠ T in far A, ∀ τ, (∀ v ∈ T.primes, Deep v → ∀ m, ev ⟨frob v, m⟩ τ = 0) → τ ∈ W} ⟨⊤, .of_forall fun _ _ _ => trivial⟩
  refine Eventually.mono hW fun _ k τ h z => funext fun g => by_contra fun ne => ?_
  obtain ⟨T, ker⟩ := have : Nonempty D.K.Lev := ⟨S⟩; h.ker.exists
  obtain ⟨v, a, -, m, far⟩ := far_frob (A := A) T (closed_val (cl τ h.cont)).isOpen_compl
    (fun g n x ⟨y, z, e⟩ => n ⟨_, (h.conj x⁻¹ y).trans z, by rw [MulAut.conjNormal_apply, e]; group⟩)
    (fun g n x m ⟨y, z, e⟩ => n ⟨_, (ker ⟨x, eps_pKer T m⟩⁻¹ ((pKer T).inv_mem m) y).trans z, by simp [e]⟩)
    ⟨g, mt Subtype.val_injective.mem_set_image.1 ne, g.2⟩
  have d := deep_of_mem a
  exact mn (W ⊓ LinearMap.ker (ev ⟨frob v, eps_deep d (frob_mem v)⟩)) ((far.and hW).mono fun _ h τ z => ⟨h.2 τ z, z v h.1 d _⟩)
    (inf_lt_left.2 fun l => m ⟨_, l (k ⟨τ, h⟩ z), rfl⟩)

end ArtinAllFields.EF.RankInduction₂.InnerPoints
