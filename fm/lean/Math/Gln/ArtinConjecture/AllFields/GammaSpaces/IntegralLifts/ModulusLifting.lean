import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.CellRecursion
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
namespace IntegralLifts
variable {p m m' m'' j : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {e e' n : ℤ}

structure GradedNaturalMap (P : Cx m I) (N : Cx m' I) (e : ℤ) where
  f : ∀ i, P.M i →+ N.M i
  deg : ∀ i, Deg e (f i)
  nat : ∀ {i j} (φ : i ⟶ j) x, f j (P.map φ x) = N.map φ (f i x)

section
variable {P : Cx m I} {E : Cx m' I} {N : Cx m'' I}

theorem hext {M : Type} [AddCommGroup M] {i} (f g : P.M i →+ M) (h : ∀ n, ∀ x ∈ DifferentialGrading.X n, f x = g x) (x) : f x = g x :=
  FreeDiagramCells.of_parts (P.isDG i) (f.eqLocus g) fun n => h n _ ((P.isDG i).part_mem n x)

theorem dd (P : Cx m I) {i} (x : P.M i) : d (d x) = 0 := (P.isDG i).dd x

namespace GradedNaturalMap

def CommutesWithDifferential (g : GradedNaturalMap P N e) : Prop := ∀ i x, d (g.f i x) = g.f i (d x)

@[simps] def comp (g : GradedNaturalMap P E e) (h : GradedNaturalMap E N e') (n : ℤ) (s : e + e' = n := by omega) : GradedNaturalMap P N n :=
  ⟨fun i => (h.f i).comp (g.f i), fun i _ _ x => FreeDiagramCells.mem_cast (h.deg i (g.deg i x)), by simp [nat]⟩

@[simps] def add (g h : GradedNaturalMap P N e) : GradedNaturalMap P N e := ⟨fun i => g.f i + h.f i, fun i _ _ x => add_mem (g.deg i x) (h.deg i x), by simp [nat]⟩
@[simps] def sub (g h : GradedNaturalMap P N e) : GradedNaturalMap P N e := ⟨fun i => g.f i - h.f i, fun i _ _ x => sub_mem (g.deg i x) (h.deg i x), by simp [nat]⟩
@[simps] def smul (g : GradedNaturalMap P N e) (k : ℕ) : GradedNaturalMap P N e := ⟨fun i => k • g.f i, fun i _ _ x => nsmul_mem (g.deg i x) k, by simp [nat]⟩
@[simps] def one (P : Cx m I) : GradedNaturalMap P P 0 := ⟨fun _ => .id _, fun _ _ _ x => FreeDiagramCells.mem_cast x, fun _ _ => rfl⟩
@[simps] def D (P : Cx m I) : GradedNaturalMap P P (-1) := ⟨fun _ => d, fun i _ _ x => (P.isDG i).d_mem x, fun φ => (P.isHom φ).comm⟩
@[simps] def comap (g : GradedNaturalMap P N e) (u : J ⥤ I) : GradedNaturalMap (P.comap u) (N.comap u) e := ⟨fun j => g.f (u.obj j), fun _ => g.deg _, fun φ => g.nat (u.map φ)⟩
@[simps] def ofOver {r} (h : SphereSpectrum.Pat.IsOver P N r) : GradedNaturalMap P N 0 := ⟨r, fun i => (h.isHom i).deg, h.nat⟩

def ofNat {N : Cx m I} {f : ∀ i, P.M i → N.M i} (h : IsNat (𝟭 I) P N e f) : GradedNaturalMap P N e := ⟨fun i => .mk' (f i) (h.add i), h.deg, h.nat⟩

@[simp] theorem ofNat_f {N : Cx m I} {f : ∀ i, P.M i → N.M i} (h : IsNat (𝟭 I) P N e f) (i x) : (ofNat h).f i x = f i x := rfl

theorem isNat {N : Cx m I} (g : GradedNaturalMap P N e) : IsNat (𝟭 I) P N e fun i => g.f i := ⟨fun i => (g.f i).map_add, g.deg, g.nat⟩
theorem CommutesWithDifferential.isMap {N : Cx m I} {g : GradedNaturalMap P N e} (h : g.CommutesWithDifferential) : IsMap (𝟭 I) P N e fun i => g.f i := ⟨g.isNat, h⟩
theorem CommutesWithDifferential.isOver {g : GradedNaturalMap P N 0} (h : g.CommutesWithDifferential) : SphereSpectrum.Pat.IsOver P N g.f := ⟨fun i => ⟨g.deg i, h i⟩, g.nat⟩

theorem CommutesWithDifferential.comp {g : GradedNaturalMap P E e} {h : GradedNaturalMap E N e'} (a : g.CommutesWithDifferential) (b : h.CommutesWithDifferential) {s} : (g.comp h n s).CommutesWithDifferential := fun i x => (b i _).trans (congrArg (h.f i) (a i x))

theorem part (g : GradedNaturalMap P N 0) (i n x) : g.f i ((P.isDG i).part n x) = (N.isDG i).part n (g.f i x) :=
  hext ((g.f i).comp ((P.isDG i).part n).toAddMonoidHom) (((N.isDG i).part n).toAddMonoidHom.comp (g.f i)) (fun k x h => by
    by_cases c : k = n <;> simp [(P.isDG i).part_apply _ h, (N.isDG i).part_apply _ (g.deg i h), c]) x

theorem exists_mem (g : GradedNaturalMap P N 0) {i y} (m : y ∈ DifferentialGrading.X n) : (∃ x, g.f i x = y) → ∃ x ∈ DifferentialGrading.X n, g.f i x = y
  | ⟨x, h⟩ => ⟨_, (P.isDG i).part_mem n x, by rw [part, h, (N.isDG i).part_self m]⟩

theorem lift [NeZero m] {E : Cx m I} (fr : P.Free) (φ : GradedNaturalMap P N e) (r : GradedNaturalMap E N 0) (h : ∀ i x, ∃ y, r.f i y = φ.f i x) :
    ∃ g : GradedNaturalMap P E e, ∀ i x, r.f i (g.f i x) = φ.f i x := by
  obtain ⟨H, a, b⟩ := CellRecursion.recurse fr (FreeDiagramCells.dg E) (fun i n y a _ => a ∈ DifferentialGrading.X (n + e) ∧ r.f i a = φ.f i y) (by simp)
    (fun _ _ _ _ _ _ _ _ a b => ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩) (fun _ _ ψ _ _ _ _ a => ⟨FreeDiagramCells.map_mem E ψ a.1, by simp [nat, a.2]⟩)
    fun i n y m _ _ => r.exists_mem (φ.deg i m) (h i y)
  exact ⟨⟨fun i => (H i).toAddMonoidHom, fun i n y m => (b i n y m).1, a _ _⟩, fun i =>
    hext ((r.f i).comp (H i).toAddMonoidHom) _ fun n y m => (b i n y m).2⟩

structure Red {X : Cx p I} (ρ : GradedNaturalMap P X 0) : Prop where
  ch : ρ.CommutesWithDifferential
  surj : ∀ i, Function.Surjective (ρ.f i)
  ker : ∀ i x, ρ.f i x = 0 → ∃ y : P.M i, p • y = x

theorem Red.desc {X N : Cx p I} {ρ : GradedNaturalMap P X 0} (h : ρ.Red) (φ : GradedNaturalMap P N e) : ∃ ψ : GradedNaturalMap X N e, ∀ i x, ψ.f i (ρ.f i x) = φ.f i x := by
  have k (i) : ∃ ψ : X.M i →+ N.M i, ∀ x, ψ (ρ.f i x) = φ.f i x :=
    ⟨(ρ.f i).liftOfSurjective (h.surj i) ⟨φ.f i, fun x z => by
      obtain ⟨y, rfl⟩ := h.ker i x z
      exact (map_nsmul (φ.f i) p y).trans (ZModModule.char_nsmul_eq_zero p _)⟩, fun x => AddMonoidHom.liftOfRightInverse_comp_apply ..⟩
  choose ψ k using k
  refine ⟨⟨ψ, fun i n y m => ?_, fun θ => (h.surj _).forall.2 fun x => by rw [← ρ.nat, k, k, nat]⟩, k⟩
  obtain ⟨x, mx, rfl⟩ := ρ.exists_mem m (h.surj i y)
  exact k i x ▸ φ.deg i mx

end GradedNaturalMap

theorem red_of {E : Cx (p ^ j) I} {N : Cx p I} {r} (h : SphereSpectrum.Pat.IsRed E N r) : (GradedNaturalMap.ofOver h.1).Red := ⟨fun i => (h.isHom i).comm, h.surj, h.ker⟩

theorem null_gm {N : Cx m I} {f : ∀ i, P.M i → N.M i} (h : Null (𝟭 I) P N e f) (n : ℤ) (s : e + 1 = n := by omega) :
    ∃ H : GradedNaturalMap P N n, ∀ i x, f i x = d (H.f i x) + H.f i (d x) := let ⟨_, a, b⟩ := h; s ▸ ⟨.ofNat a, b⟩

variable (P) in
def Lifts (r : GradedNaturalMap E N 0) (φ : ∀ i, P.M i → N.M i) : Prop := ∃ g : GradedNaturalMap P E 0, g.CommutesWithDifferential ∧ ∀ i x, r.f i (g.f i x) = φ i x

theorem Lifts.htpy [NeZero m] {E : Cx m I} {r : GradedNaturalMap E N 0} {φ ψ} (h : Lifts P r φ) (fr : P.Free) (hr : r.Red) (H : GradedNaturalMap P N 1)
    (k : ∀ i x, ψ i x - φ i x = d (H.f i x) + H.f i (d x)) : Lifts P r ψ := by
  obtain ⟨g, c, e⟩ := h
  obtain ⟨T, t⟩ := H.lift fr r fun i _ => hr.surj i _
  exact ⟨g.add ((T.comp (.D E) 0).add ((GradedNaturalMap.D P).comp T 0)), fun i x => by simp [c i, dd], fun i x => by simp [← hr.ch i, t, e, ← k]⟩
end

def RelativeObstructionVanishes (u : I ⥤ J) (P : Cx m I) (Q : Cx m J) (N : Cx p J) (a : ∀ i, P.M i → Q.M (u.obj i)) : Prop :=
  ∀ (α : GradedNaturalMap Q N (-1)) (β : GradedNaturalMap P (N.comap u) 0), (∀ j y, d (α.f j y) + α.f j (d y) = 0) → (∀ i x, d (β.f i x) + α.f _ (a i x) = β.f i (d x)) →
    ∃ (γ : GradedNaturalMap Q N 0) (η : GradedNaturalMap P (N.comap u) 1), (∀ j y, α.f j y = γ.f j (d y) - d (γ.f j y)) ∧
      ∀ i x, β.f i x = γ.f _ (a i x) + (d (η.f i x) + η.f i (d x))

variable {u : I ⥤ J} {P : Cx m I} {Q : Cx m J} {X : Cx p I} {Y N : Cx p J}

theorem RelativeObstructionVanishes.red {a h} (o : RelativeObstructionVanishes u X Y N a) {ρ : GradedNaturalMap P X 0} {τ : GradedNaturalMap Q Y 0} (hρ : ρ.Red) (hτ : τ.Red) (c : ∀ i x, τ.f _ (h i x) = a i (ρ.f i x)) :
    RelativeObstructionVanishes u P Q N h := fun α β h₁ h₂ => by
  obtain ⟨α', a⟩ := hτ.desc α
  obtain ⟨β', b⟩ := hρ.desc β
  obtain ⟨γ, η, k₁, k₂⟩ := o α' β' (fun j => (hτ.surj j).forall.2 fun y => by rw [hτ.ch, a, a, h₁])
    fun i => (hρ.surj i).forall.2 fun x => by rw [hρ.ch, ← c, a, b, b, h₂]
  exact ⟨τ.comp γ 0, ρ.comp η 1, fun j y => by rw [← a, k₁, hτ.ch]; rfl, fun i x => by rw [← b, k₂, hρ.ch, ← c]; rfl⟩

theorem exists_sign (Q : Cx m J) : ∃ s : GradedNaturalMap Q Q 0, (∀ j y, s.f j (s.f j y) = y) ∧ ∀ j y, d (s.f j y) = -s.f j (d y) := by
  have k (j) : ∃ s : Q.M j →+ Q.M j, ∀ (n : ℤ) y, y ∈ DifferentialGrading.X n → s y = (n.negOnePow : ℤ) • y :=
    let ⟨s, h⟩ := (Q.isDG j).exists_glue (N := Q.M j) fun n => (n.negOnePow : ℤ) • (.id : Q.M j →ₗ[ZMod m] Q.M j)
    ⟨s.toAddMonoidHom, h⟩
  choose s h using k
  exact ⟨⟨s, fun j n y m => by rw [h j n y m, add_zero]; exact zsmul_mem m _, fun {i j} φ =>
      hext ((s j).comp (Q.map φ)) ((Q.map φ).comp (s i)) fun n y m => by simp [h _ _ _ m, h _ _ _ (FreeDiagramCells.map_mem Q φ m)]⟩,
    fun j => hext ((s j).comp (s j)) (.id _) fun n y m => by simp [h _ _ _ m, smul_smul],
    fun j => hext (AddMonoidHom.comp d (s j)) (-(s j).comp d) fun n y m => by simp [h _ _ _ m, h _ _ _ ((Q.isDG j).d_mem m), Int.negOnePow_sub]⟩

theorem relativeObstructionVanishes_of_null {a} (ha : IsMap u X Y 0 a)
    (surj : ∀ h, IsMap u X N 0 h → ∃ g : ∀ j, Y.M j → N.M j, IsMap (𝟭 J) Y N 0 g ∧ Null u X N 0 fun i y => h i y - g (u.obj i) (a i y))
    (inj : ∀ g : ∀ j, Y.M j → N.M j, IsMap (𝟭 J) Y N (-1) g → Null u X N (-1) (fun i y => g (u.obj i) (a i y)) → Null (𝟭 J) Y N (-1) g) :
    RelativeObstructionVanishes u X Y N a := fun α β h₁ h₂ => by
  obtain ⟨γ, k⟩ : ∃ γ : GradedNaturalMap Y N 0, ∀ j y, α.f j y = γ.f j (d y) - d (γ.f j y) := by
    obtain ⟨s, ss, ds⟩ := exists_sign N
    obtain ⟨γ, k⟩ := null_gm (inj _ (GradedNaturalMap.CommutesWithDifferential.isMap (g := α.comp s (-1)) fun j y => by simp [ds, eq_neg_of_add_eq_zero_left (h₁ j y)])
      ⟨_, isNat_comap.1 (β.comp (s.comap u) 0).isNat, fun i x => by simp [ds, ← h₂]⟩) 0
    exact ⟨γ.comp s 0, fun j y => by simpa [ss, ds, add_comm] using congrArg (s.f j) (k j y)⟩
  have c : (β.sub ((GradedNaturalMap.ofNat (N := Y.comap u) (isNat_comap.2 ha.1)).comp (γ.comap u) 0)).CommutesWithDifferential := fun i x => by
    change d (β.f i x - γ.f _ (a i x)) = β.f i (d x) - γ.f _ (a i (d x))
    rw [← h₂, k, ha.comm, map_sub]; abel
  obtain ⟨δ, hδ, z⟩ := surj _ (isMap_comap.1 c.isMap)
  obtain ⟨η, e⟩ := null_gm (null_comap.2 z) 1
  have dδ (j y) : d (δ j y) = δ j (d y) := hδ.comm j y
  refine ⟨γ.add (.ofNat hδ.1), η, fun j y => by simp [k, dδ], fun i x => ?_⟩
  rw [← e]
  change _ = γ.f _ (a i x) + δ _ (a i x) + (β.f i x - γ.f _ (a i x) - δ _ (a i x))
  abel

theorem flat_pow {E : Cx (p ^ j) J} {r} (h : SphereSpectrum.Pat.IsRed E N r) (i) : ∀ k < j, ∀ x, p ^ k • x = 0 → r i x = 0
  | 0, _, x, e => by simp_all
  | k + 1, l, x, e => by
    obtain ⟨y, hy⟩ := h.flat i (p ^ k • x) (by rwa [smul_smul, ← pow_succ'])
    have := flat_pow h i k (by omega) (x - p • p ^ (j - 2 - k) • y) (by
      rw [smul_sub, ← hy, smul_smul, smul_smul, ← pow_succ, ← pow_add, show k + 1 + (j - 2 - k) = j - 1 by omega, sub_self])
    rwa [map_sub, map_nsmul, ZModModule.char_nsmul_eq_zero p, sub_zero] at this

theorem RelativeObstructionVanishes.lifts [NeZero p] {P : Cx (p ^ j) I} {Q : Cx (p ^ j) J} {h : GradedNaturalMap P (Q.comap u) 0} (o : RelativeObstructionVanishes u P Q N fun i => h.f i) (hh : h.CommutesWithDifferential) (fP : P.Free) (fQ : Q.Free) {E : Cx (p ^ j) J}
    {r : GradedNaturalMap E N 0} (hr : r.Red) (flat : ∀ i, ∀ k < j, ∀ x, p ^ k • x = 0 → r.f i x = 0) {φ : GradedNaturalMap Q N 0} (hφ : φ.CommutesWithDifferential)
    (l : Lifts P (r.comap u) fun i x => φ.f _ (h.f i x)) : Lifts Q r fun j => φ.f j := by
  have z {k} (l : j ≤ k) {i} (x : E.M i) : p ^ k • x = 0 := by
    obtain ⟨c, e⟩ := pow_dvd_pow p l
    rw [e, mul_smul, ZModModule.char_nsmul_eq_zero]
  suffices ∀ k, ∃ (G : GradedNaturalMap Q E 0) (g : GradedNaturalMap P (E.comap u) 0), g.CommutesWithDifferential ∧ (∀ i y, r.f i (G.f i y) = φ.f i y) ∧
      (∀ i y, ∃ w, p ^ (k + 1) • w = d (G.f i y) - G.f i (d y)) ∧ ∀ i x, ∃ w, p ^ (k + 1) • w = g.f i x - G.f _ (h.f i x) by
    obtain ⟨G, _, -, a, b, -⟩ := this j
    exact ⟨G, fun i y => let ⟨w, e⟩ := b i y; sub_eq_zero.1 (e.symm.trans (z j.le_succ w)), a⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨G, a⟩ := φ.lift fQ r fun i _ => hr.surj i _
    obtain ⟨g, c, b⟩ := l
    rw [zero_add, pow_one]
    exact ⟨G, g, c, a, fun i y => hr.ker _ _ (by rw [map_sub, ← hr.ch, a, a, hφ, sub_self]), fun i x =>
      hr.ker _ _ (by rw [map_sub, a]; exact sub_eq_zero.2 (b i x))⟩
  | succ k ih =>
    obtain ⟨G, g, c, e, a, b⟩ := ih
    obtain le | lt := le_or_gt j (k + 1)
    · exact ⟨G, g, c, e, fun i y => (a i y).imp fun w h => by rw [← h, z le, z (by omega)], fun i y => (b i y).imp fun w h => by rw [← h, z le, z (by omega)]⟩
    have qz {i} (y : N.M i) : p ^ (k + 1) • y = 0 := by rw [pow_succ', mul_smul, ZModModule.char_nsmul_eq_zero]
    replace flat := fun i => flat i _ lt
    rw [pow_succ]
    generalize p ^ (k + 1) = q at a b qz flat
    obtain ⟨α, a⟩ : ∃ α : GradedNaturalMap Q E (-1), ∀ i y, q • α.f i y = d (G.f i y) - G.f i (d y) :=
      ((G.comp (.D E) (-1)).sub ((GradedNaturalMap.D Q).comp G (-1))).lift fQ ((GradedNaturalMap.one E).smul q) a
    obtain ⟨β, b⟩ : ∃ β : GradedNaturalMap P (E.comap u) 0, ∀ i x, q • β.f i x = g.f i x - G.f _ (h.f i x) :=
      (g.sub (h.comp (G.comap u) 0)).lift fP ((GradedNaturalMap.one (E.comap u)).smul q) b
    obtain ⟨γ', η', k₁, k₂⟩ := o (α.comp r (-1)) (β.comp (r.comap u) 0)
      (fun i y => by
        simpa [hr.ch i] using flat i (d (α.f i y) + α.f i (d y)) (by rw [smul_add, ← map_nsmul d, a, a]; simp [dd]))
      fun i x => by
        simpa [hr.ch _, sub_eq_zero] using flat _ (d (β.f i x) + α.f _ (h.f i x) - β.f i (d x)) (by
          rw [smul_sub, smul_add, ← map_nsmul d, a, b, b, ← hh, ← c]; simp)
    obtain ⟨γ, eγ⟩ := γ'.lift fQ r fun i _ => hr.surj i _
    obtain ⟨η, eη⟩ := η'.lift fP (r.comap u) fun i _ => hr.surj _ _
    have up {i} {x y w : E.M i} (h : r.f i x = r.f i y) (k : q • x - q • y = w) : ∃ v, (q * p) • v = w :=
      (hr.ker i (x - y) (by simp [h])).imp fun v e => by rw [mul_smul, e, smul_sub, k]
    refine ⟨G.add (γ.smul q), g.sub (((η.comp (.D _) 0).add ((GradedNaturalMap.D P).comp η 0)).smul q), fun i x => by simp [c i, dd], by simp [e, qz],
      fun i y => up (x := α.f i y) (y := γ.f i (d y) - d (γ.f i y)) ((k₁ i y).trans (by simp [← eγ, hr.ch i])) ?_,
      fun i x => up (x := β.f i x) (y := γ.f _ (h.f i x) + (d (η.f i x) + η.f i (d x))) ((k₂ i x).trans (by simp [← eγ, ← eη, hr.ch _])) ?_⟩
    · rw [a]; simp [smul_sub]; abel
    · rw [b]; simp; abel

theorem quasiIso_of_quasiIso_reduction {P E : Cx (p ^ j) J} {ρ : GradedNaturalMap P Y 0} {r : GradedNaturalMap E N 0} (hρ : ρ.Red) (hr : r.Red) {g : GradedNaturalMap P E 0} (c : g.CommutesWithDifferential) {i} {f : Y.M i →+ N.M i}
    (fP : ∀ k < j, ∀ x, p ^ k • x = 0 → ρ.f i x = 0) (fE : ∀ k < j, ∀ x, p ^ k • x = 0 → r.f i x = 0)
    (e : ∀ x, r.f i (g.f i x) = f (ρ.f i x)) (q : IsQuasiIsomorphism f) : IsQuasiIsomorphism (g.f i) := by
  have df : ∀ y, d (f y) = f (d y) := (hρ.surj i).forall.2 fun x => by rw [hρ.ch, ← e, ← e, hr.ch, c]
  have cone (x y) (a : d x = 0) (b : d y = f x) : ∃ u v, x = d u ∧ y = f u - d v := by
    obtain ⟨u, rfl⟩ := q.1 x y a b
    obtain ⟨w, v, h, k⟩ := q.2 (y - f u) (by simp [b, df])
    exact ⟨u + w, v, by simp [h], by rw [map_add, k]; abel⟩
  have key (x y) (a : d x = 0) (b : d y = g.f i x) : ∀ k ≤ j, ∃ u v x' y', x = d u + p ^ k • x' ∧ y = g.f i u - d v + p ^ k • y' := by
    intro k l
    induction k with
    | zero => exact ⟨0, 0, x, y, by simp⟩
    | succ k ih =>
      obtain ⟨u, v, x', y', rfl, rfl⟩ := ih (by omega)
      have h₁ := fP k l (d x') (by simpa [dd] using a)
      have h₂ := fE k l (d y' - g.f i x') (by simpa [dd, c i, smul_sub, sub_eq_zero] using b)
      obtain ⟨u', v', s, t⟩ := cone (ρ.f i x') (r.f i y') ((hρ.ch _ _).trans h₁) (by rwa [hr.ch, ← e, ← sub_eq_zero, ← map_sub])
      obtain ⟨u', rfl⟩ := hρ.surj i u'
      obtain ⟨v', rfl⟩ := hr.surj i v'
      obtain ⟨x'', s⟩ := hρ.ker i (x' - d u') (by simp [s, hρ.ch i])
      obtain ⟨y'', t⟩ := hr.ker i (y' - (g.f i u' - d v')) (by simp [t, e, hr.ch i])
      refine ⟨u + p ^ k • u', v + p ^ k • v', x'', y'', ?_, ?_⟩ <;> simp only [pow_succ, mul_smul, s, t, map_add, map_nsmul, smul_sub] <;> abel
  refine ⟨fun x y a b => ?_, fun y b => ?_⟩
  · obtain ⟨u, _, _, _, h, -⟩ := key x y a b j le_rfl
    exact ⟨u, by rw [h, ZModModule.char_nsmul_eq_zero, add_zero]⟩
  · obtain ⟨u, v, _, _, h, k⟩ := key 0 y (by simp) (by simpa) j le_rfl
    rw [ZModModule.char_nsmul_eq_zero, add_zero] at h k
    exact ⟨u, v, h.symm, by simp [k]⟩

end IntegralLifts
end ArtinAllFields.GammaSpaceModel
