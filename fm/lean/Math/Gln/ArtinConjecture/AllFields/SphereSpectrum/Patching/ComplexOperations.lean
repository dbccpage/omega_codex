import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeDiagramCells
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SpectraAxioms
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.Pat.Ops
open Ch FreeDiagramCells
variable {p : ℕ} {J : Type} [SmallCategory J] {X Y Z : Cx p J}

structure DegreeZeroChainMap₂ (X Y : Cx p J) where
  f : ∀ j, X.M j →+ Y.M j
  mem : ∀ {j n x}, x ∈ DifferentialGrading.X n → f j x ∈ DifferentialGrading.X n
  nat : ∀ i j (φ : i ⟶ j) x, f j (X.map φ x) = Y.map φ (f i x)
  comm : ∀ j x, d (f j x) = f j (d x)

theorem DegreeZeroChainMap₂.isMap (f : DegreeZeroChainMap₂ X Y) : IsMap (𝟭 J) X Y 0 fun j => f.f j :=
  ⟨⟨fun j => (f.f j).map_add, fun _ _ _ m => mem_cast (f.mem m), f.nat _ _⟩, f.comm⟩

theorem exists_degreeZeroChainMap {f : ∀ j, X.M j → Y.M j} (m : IsMap (𝟭 J) X Y 0 f) : ∃ g : DegreeZeroChainMap₂ X Y, f = fun j => ⇑(g.f j) :=
  ⟨⟨fun j => .mk' (f j) (m.add j), fun h => mem_cast (m.deg _ h), fun _ _ => m.nat, m.comm⟩, rfl⟩

theorem DegreeZeroChainMap₂.part (f : DegreeZeroChainMap₂ X Y) (j n x) : f.f j ((X.isDG j).part n x) = (Y.isDG j).part n (f.f j x) := by
  simpa using Deg.map_part (f := f.f j) (e := 0) (fun _ _ m => mem_cast (f.mem m)) (X.isDG j) (Y.isDG j) n x

def DegreeZeroChainMap₂.id (X : Cx p J) : DegreeZeroChainMap₂ X X := ⟨fun _ => .id _, fun h => h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
def DegreeZeroChainMap₂.zero : DegreeZeroChainMap₂ X Y := ⟨fun _ => 0, fun _ => zero_mem _, by simp, by simp⟩
def DegreeZeroChainMap₂.comp (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ Y Z) : DegreeZeroChainMap₂ X Z := ⟨fun j => (g.f j).comp (f.f j), fun h => g.mem (f.mem h), by simp [nat], by simp [comm]⟩
def DegreeZeroChainMap₂.sub (f g : DegreeZeroChainMap₂ X Y) : DegreeZeroChainMap₂ X Y := ⟨fun j => f.f j - g.f j, fun h => sub_mem (f.mem h) (g.mem h), by simp [nat], by simp [comm]⟩

theorem dd (X : Cx p J) {j} (x : X.M j) : d (d x) = 0 := (X.isDG j).dd x
theorem d_mem {j m n} {x : X.M j} (h : x ∈ DifferentialGrading.X m) (e : m - 1 = n := by omega) : d x ∈ DifferentialGrading.X n := e ▸ (X.isDG j).d_mem h
theorem of_neg {j n} {x : X.M j} (h : x ∈ DifferentialGrading.X n) (l : n < 0 := by omega) : x = 0 := ((X.isDG j).neg n l).le h

theorem DegreeZeroChainMap₂.qis (f : DegreeZeroChainMap₂ X Y) {j} (h : ∀ n, 0 ≤ n → (∀ x ∈ DifferentialGrading.X n, ∀ y ∈ DifferentialGrading.X (n + 1), d x = 0 → d y = f.f j x → ∃ z, d z = x) ∧
    ∀ y ∈ DifferentialGrading.X n, d y = 0 → ∃ x z, d x = 0 ∧ f.f j x = y + d z) : IsQuasiIsomorphism (f.f j) := by
  refine ⟨fun x y a b => of_parts (X.isDG j) d.range fun n => ?_, fun y a => ?_⟩
  · by_cases l : n < 0; · rw [of_neg ((X.isDG j).part_mem n x)]; exact zero_mem _
    exact (h n (by omega)).1 _ (IsDifferentialGraded.part_mem _ _ _) _ ((Y.isDG j).part_mem _ y) (by simp [IsDifferentialGraded.d_part, a]) (by simp [IsDifferentialGraded.d_part, b, part])
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 <| of_parts (x := y) (Y.isDG j) (d.ker.map (f.f j) ⊔ d.range) fun n => by
    by_cases l : n < 0; · rw [of_neg ((Y.isDG j).part_mem n y)]; exact zero_mem _
    obtain ⟨x, z, hx, e⟩ := (h n (by omega)).2 _ ((Y.isDG j).part_mem _ y) (by simp [IsDifferentialGraded.d_part, a])
    exact AddSubgroup.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨-z, rfl⟩, by simp [e]⟩
  exact ⟨x, -z, hx, by simp [← e]⟩

structure IsShortExactComplexes₂ (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ Y Z) : Prop where
  inj : ∀ j, Injective (f.f j)
  exact : ∀ j y, g.f j y = 0 ↔ ∃ x, f.f j x = y
  surj : ∀ j, Surjective (g.f j)

structure Pre (A : J → Type) [∀ j, AddCommGroup (A j)] extends Dg A where
  δ : ∀ j, A j →+ A j
  gr : ∀ j, ℤ → AddSubgroup (A j)
  δδ : ∀ j x, δ j (δ j x) = 0
  δ_mem : ∀ j n, ∀ x ∈ gr j n, δ j x ∈ gr j (n - 1)
  δ_map : ∀ i j (φ : i ⟶ j) x, δ j (map φ x) = map φ (δ i x)
  map_gr : ∀ i j (φ : i ⟶ j) n, ∀ x ∈ gr i n, map φ x ∈ gr j n
  part : ∀ j n, ∃ f : A j →+ A j, ∀ i, ∀ x ∈ gr j i, f x = if i = n then x else 0

namespace Pre
variable {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)] (Q : Pre A)

def Good : Prop := ∀ j, (∀ n < 0, ∀ x ∈ Q.gr j n, x = 0) ∧ ∀ S, (∀ n, Q.gr j n ≤ S) → ∀ x, x ∈ S

abbrev cx (h : Q.Good) : Cx p J :=
  letI (j : J) : DifferentialGrading (A j) := ⟨Q.δ j, Q.gr j⟩
  { M := A, map := Q.map, map_id := Q.map_id, map_comp := Q.map_comp
    isHom φ := ⟨fun n x m => by rw [add_zero]; exact Q.map_gr _ _ φ n x m, Q.δ_map _ _ φ⟩
    isDG j := ⟨ZMod.map_smul _, fun r _ _ m => ZMod.smul_mem m r, Q.δδ j, Q.δ_mem j _ _, internal_of_part (Q.part j) (h j).2,
      fun n l => le_bot_iff.1 ((h j).1 n l)⟩ }

variable (p) in
theorem exists_trunc : ∃ (P : Cx p J) (ι : ∀ j, P.M j →+ A j), (∀ j, Injective (ι j)) ∧ (∀ j y, ι j (d y) = Q.δ j (ι j y)) ∧
    (∀ i j (φ : i ⟶ j) y, ι j (P.map φ y) = Q.map φ (ι i y)) ∧ (∀ {j n y}, y ∈ DifferentialGrading.X n ↔ ι j y ∈ Q.gr j n) ∧
    ∀ j n, ∀ x ∈ Q.gr j n, (n < 0 → x = 0) → (n ≤ 0 → Q.δ j x = 0) → ∃ y, ι j y = x := by
  obtain ⟨G, hG⟩ : ∃ G : ∀ j, ℤ → AddSubgroup (A j), ∀ {j n x}, x ∈ G j n ↔ x ∈ Q.gr j n ∧ (n < 0 → x = 0) ∧ (n ≤ 0 → Q.δ j x = 0) :=
    ⟨fun j n => Q.gr j n ⊓ ((⨅ _ : n < 0, ⊥) ⊓ ⨅ _ : n ≤ 0, (Q.δ j).ker), by simp [AddSubgroup.mem_iInf]⟩
  obtain ⟨S, le, ind⟩ : ∃ S : ∀ j, AddSubgroup (A j), (∀ j n, G j n ≤ S j) ∧ ∀ j T, (∀ n, G j n ≤ T) → S j ≤ T :=
    ⟨fun j => ⨆ n, G j n, fun j => le_iSup _, fun j T => iSup_le⟩
  choose f hf using Q.part
  have h₁ j : S j ≤ (S j).comap (Q.δ j) := ind _ _ fun n x m =>
    le j _ (hG.2 ⟨Q.δ_mem _ _ _ (hG.1 m).1, fun _ => (hG.1 m).2.2 (by omega), fun _ => Q.δδ _ _⟩)
  have h₂ {i j} (φ : i ⟶ j) : S i ≤ (S j).comap (Q.map φ) := ind _ _ fun n x m =>
    le j _ (hG.2 ⟨Q.map_gr _ _ _ _ _ (hG.1 m).1, fun h => by simp [(hG.1 m).2.1 h], fun h => by simp [Q.δ_map, (hG.1 m).2.2 h]⟩)
  have h₃ j n : S j ≤ (G j n).comap (f j n) := ind _ _ fun i x m => by
    rw [AddSubgroup.mem_comap, hf j n i x (hG.1 m).1]; split_ifs with h; exacts [h ▸ m, zero_mem _]
  let r {i j} (g : A i →+ A j) (h : S i ≤ (S j).comap g) : S i →+ S j := (g.comp (S i).subtype).codRestrict _ fun x => h x.2
  let P : Pre fun j => S j := ⟨⟨fun φ => r _ (h₂ φ), fun _ _ => Subtype.ext (Q.map_id _ _), fun _ _ _ => Subtype.ext (Q.map_comp _ _ _)⟩,
    fun j => r _ (h₁ j), fun j n => (Q.gr j n).comap (S j).subtype, fun _ _ => Subtype.ext (Q.δδ _ _), fun j n x => Q.δ_mem j n x,
    fun _ _ _ _ => Subtype.ext (Q.δ_map _ _ _ _), fun i j φ n x => Q.map_gr i j φ n x, fun j n =>
      ⟨r (f j n) fun _ m => le j n (h₃ j n m), fun i x m => Subtype.ext ((hf j n i x m).trans (by split_ifs <;> rfl))⟩⟩
  let _ j : Module (ZMod p) (S j) := (AddSubgroup.toZModSubmodule p (S j)).module
  have : P.Good := fun j => ⟨fun n l x m => by simpa [hf j n n x m] using (hG.1 (h₃ j n x.2)).2.1 l, fun T h x => by
    obtain ⟨y, a, b⟩ := ind j (T.map (S j).subtype) (fun n y m => ⟨⟨y, le j n m⟩, h n (hG.1 m).1, rfl⟩) x.2
    exact Subtype.ext b ▸ a⟩
  exact ⟨P.cx this, fun j => (S j).subtype, fun _ => Subtype.val_injective, fun _ _ => rfl, fun _ _ _ _ => rfl, Iff.rfl,
    fun j n x a b c => ⟨⟨x, le j n (hG.2 ⟨a, b, c⟩)⟩, rfl⟩⟩
end Pre

def pre (X : Cx p J) : Pre X.M := ⟨dg X, fun _ => d, fun _ => DifferentialGrading.X, fun _ => dd X, fun _ _ _ m => d_mem m, fun _ _ => X.d_map,
  fun _ _ φ _ _ => map_mem X φ, fun j n => ⟨((X.isDG j).part n).toAddMonoidHom, fun _ _ => (X.isDG j).part_apply n⟩⟩

theorem exists_ker (g : DegreeZeroChainMap₂ Y Z) (h : ∀ j, Surjective (g.f j)) : ∃ (X : Cx p J) (f : DegreeZeroChainMap₂ X Y), IsShortExactComplexes₂ f g := by
  obtain ⟨P, ι, inj, hd, hm, mem, su⟩ := Pre.exists_trunc p (A := Y.M) ⟨dg Y, fun _ => d, fun j n => DifferentialGrading.X n ⊓ (g.f j).ker, fun _ => dd Y,
    fun j n x m => ⟨d_mem m.1, by simp [← g.comm, show g.f j x = 0 from m.2]⟩, fun _ _ => Y.d_map,
    fun i j φ n x m => ⟨map_mem Y φ m.1, by simp [g.nat, show g.f i x = 0 from m.2]⟩,
    fun j n => ((pre Y).part j n).imp fun _ h i x m => h i x m.1⟩
  refine ⟨P, ⟨ι, fun m => (mem.1 m).1, hm, fun _ _ => (hd _ _).symm⟩, inj, fun j y => ⟨fun e => ?_, ?_⟩, h⟩
  · refine of_parts (Y.isDG j) (ι j).range fun n => ?_
    have m := (Y.isDG j).part_mem n y
    exact su j n _ ⟨m, by simp [g.part, e]⟩ (fun _ => of_neg m) fun _ => of_neg (d_mem m rfl)
  · rintro ⟨x, rfl⟩
    exact of_parts (P.isDG j) ((g.f j).comp (ι j)).ker fun n => (mem.1 (IsDifferentialGraded.part_mem _ _ _)).2

theorem exists_coker (f : DegreeZeroChainMap₂ X Y) (h : ∀ j, Injective (f.f j)) : ∃ (Z : Cx p J) (g : DegreeZeroChainMap₂ Y Z), IsShortExactComplexes₂ f g := by
  let q j := QuotientAddGroup.mk' (f.f j).range
  have su j : Surjective (q j) := QuotientAddGroup.mk'_surjective _
  let P : Pre fun j => Y.M j ⧸ (f.f j).range :=
    { map φ := QuotientAddGroup.map _ _ (Y.map φ) (by rintro _ ⟨x, rfl⟩; exact ⟨_, f.nat _ _ φ x⟩)
      map_id j := (su j).forall.2 fun x => congrArg (q j) (Y.map_id j x)
      map_comp φ ψ := (su _).forall.2 fun x => congrArg (q _) (Y.map_comp φ ψ x)
      δ j := QuotientAddGroup.map _ _ d (by rintro _ ⟨x, rfl⟩; exact ⟨_, (f.comm j x).symm⟩)
      gr j n := (DifferentialGrading.X n).map (q j)
      δδ j := (su j).forall.2 fun x => congrArg (q j) (dd Y x)
      δ_mem := by rintro j n _ ⟨x, m, rfl⟩; exact ⟨_, d_mem m, rfl⟩
      δ_map i j φ := (su i).forall.2 fun x => congrArg (q j) (Y.d_map φ x)
      map_gr := by rintro i j φ n _ ⟨x, m, rfl⟩; exact ⟨_, map_mem Y φ m, rfl⟩
      part j n := ⟨QuotientAddGroup.map _ _ ((Y.isDG j).part n).toAddMonoidHom (by rintro _ ⟨x, rfl⟩; exact ⟨_, f.part j n x⟩), by
        rintro i _ ⟨x, m, rfl⟩
        exact (congrArg (q j) ((Y.isDG j).part_apply n m)).trans (by split_ifs <;> rfl)⟩ }
  let _ j : Module (ZMod p) (Y.M j ⧸ (f.f j).range) := Submodule.Quotient.module (AddSubgroup.toZModSubmodule p (f.f j).range)
  have : P.Good := fun j => ⟨by rintro n l _ ⟨x, m, rfl⟩; rw [of_neg m]; rfl, fun S h => (su j).forall.2 fun x =>
    of_parts (Y.isDG j) (S.comap (q j)) fun n => h n ⟨_, IsDifferentialGraded.part_mem _ _ _, rfl⟩⟩
  exact ⟨P.cx this, ⟨q, fun m => ⟨_, m, rfl⟩, fun _ _ _ _ => rfl, fun _ _ => rfl⟩, h, fun j y => QuotientAddGroup.eq_zero_iff y, su⟩

theorem exists_pi {ι : Type} (X : ι → Cx p J) : ∃ (P : Cx p J) (π : ∀ i, DegreeZeroChainMap₂ P (X i)), IsPi X P fun i j => (π i).f j := by
  let r {j k} (g : ∀ i, (X i).M j →+ (X i).M k) : (∀ i, (X i).M j) →+ ∀ i, (X i).M k :=
    .mk' (fun x i => g i (x i)) fun _ _ => funext fun i => (g i).map_add _ _
  obtain ⟨P, e, inj, hd, hm, mem, su⟩ := Pre.exists_trunc p (A := fun j => ∀ i, (X i).M j)
    ⟨⟨fun φ => r fun i => (X i).map φ, fun _ _ => funext fun i => (X i).map_id _ _, fun _ _ _ => funext fun i => (X i).map_comp _ _ _⟩,
    fun _ => r fun _ => d, fun j n => .pi .univ fun _ => DifferentialGrading.X n, fun _ _ => funext fun i => dd (X i) _,
    fun j n x m i h => d_mem (m i h), fun _ _ _ _ => funext fun i => (X i).d_map _ _, fun _ _ φ n x m i h => map_mem _ φ (m i h),
    fun j n => ⟨r fun i => (((X i).isDG j).part n).toAddMonoidHom, fun _ _ m => funext fun i =>
      (((X i).isDG j).part_apply n (m i trivial)).trans (by split_ifs <;> rfl)⟩⟩
  refine ⟨P, fun i => ⟨fun j => (Pi.evalAddMonoidHom _ i).comp (e j), fun m => mem.1 m i trivial, fun _ _ _ _ => congrFun (hm _ _ _ _) i,
    fun _ _ => (congrFun (hd _ _) i).symm⟩, fun _ => DegreeZeroChainMap₂.isMap _, fun j n x m => ?_, fun j _ y _ h => (map_eq_zero_iff _ (inj j)).1 (funext h)⟩
  obtain ⟨y, rfl⟩ := su j n x (fun i _ => m i) (fun _ => funext fun i => of_neg (m i)) fun _ => funext fun i => of_neg (d_mem (m i) rfl)
  exact ⟨y, mem.2 fun i _ => m i, fun _ => rfl⟩

section
variable {ι : Type} {V : ι → Cx p J} {P : Cx p J} {π : ∀ i, DegreeZeroChainMap₂ P (V i)} (h : IsPi V P fun i j => (π i).f j)
include h

theorem pi_ext {j} {x y : P.M j} (e : ∀ i, (π i).f j x = (π i).f j y) : x = y :=
  sub_eq_zero.1 (of_parts (P.isDG j) ⊥ fun n => h.inj j n _ (IsDifferentialGraded.part_mem _ _ _) fun i => by simp [DegreeZeroChainMap₂.part, e])

theorem pi_nat {e} {f : ∀ i j, X.M j → (V i).M j} (m : ∀ i, IsNat (𝟭 J) X (V i) e (f i)) :
    ∃ g : ∀ j, X.M j → P.M j, IsNat (𝟭 J) X P e g ∧ ∀ i j x, (π i).f j (g j x) = f i j x := by
  have key j n x (hx : x ∈ DifferentialGrading.X n) := h.surj j _ (fun i => f i j x) fun i => (m i).deg j hx
  choose g hg using fun j => (X.isDG j).induct (p := fun x => ∃ y, ∀ i, (π i).f j y = f i j x)
    (fun n x hx => (key j n x hx).imp fun _ h => h.2) fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun i => by
      rw [map_add, ha, hb]; exact ((m i).add j _ _).symm⟩
  refine ⟨g, ⟨fun j x y => pi_ext h (j := j) (y := g j x + g j y) fun i => ?_, fun j n x hx => ?_,
    fun {j k} φ x => pi_ext h (j := k) (y := P.map φ (g j x)) fun i => ?_⟩, fun i j x => hg j x i⟩
  · simp only [map_add, hg]; exact (m i).add j x y
  · obtain ⟨y, a, b⟩ := key j n x hx
    rwa [pi_ext h fun i => (hg j x i).trans (b i).symm]
  · simp only [DegreeZeroChainMap₂.nat, hg]; exact (m i).nat φ x

theorem pi_lift (f : ∀ i, DegreeZeroChainMap₂ X (V i)) : ∃ g : DegreeZeroChainMap₂ X P, ∀ i j x, (π i).f j (g.f j x) = (f i).f j x := by
  obtain ⟨g, a, b⟩ := pi_nat h fun i => (f i).isMap.1
  have this j x : d (g j x) = g j (d x) := pi_ext h fun i => by rw [← DegreeZeroChainMap₂.comm, b, b, DegreeZeroChainMap₂.comm]
  obtain ⟨g, rfl⟩ := exists_degreeZeroChainMap ⟨a, this⟩
  exact ⟨g, b⟩

theorem pi_null {f : ∀ j, X.M j → P.M j} (k : ∀ i, Null (𝟭 J) X (V i) 0 fun j x => (π i).f j (f j x)) : Null (𝟭 J) X P 0 f := by
  choose l m e using k
  obtain ⟨g, a, b⟩ := pi_nat h m
  have this j x : f j x = d (g j x) + g j (d x) := pi_ext h fun i => by rw [map_add, ← DegreeZeroChainMap₂.comm, b, b]; exact e i j x
  exact ⟨g, a, this⟩
end

abbrev two (X Y : Cx p J) (s t : ℤ) (δ : ∀ j, X.M j × Y.M j → X.M j × Y.M j) (add : ∀ j x y, δ j (x + y) = δ j x + δ j y)
    (δδ : ∀ j x, δ j (δ j x) = 0) (nat : ∀ i j (φ : i ⟶ j) x, δ j (X.map φ x.1, Y.map φ x.2) = (X.map φ (δ i x).1, Y.map φ (δ i x).2))
    (mem : ∀ j n x, x.1 ∈ DifferentialGrading.X (n - s) → x.2 ∈ DifferentialGrading.X (n - t) → (δ j x).1 ∈ DifferentialGrading.X (n - 1 - s) ∧ (δ j x).2 ∈ DifferentialGrading.X (n - 1 - t)) :
    Pre fun j => X.M j × Y.M j :=
  ⟨FreeDiagramCells.prod (dg X) (dg Y), fun j => .mk' _ (add j), fun _ n => (DifferentialGrading.X (n - s)).prod (DifferentialGrading.X (n - t)), δδ, fun j n x m => mem j n x m.1 m.2, nat,
    fun _ _ φ _ _ m => ⟨map_mem X φ m.1, map_mem Y φ m.2⟩, fun j n =>
    ⟨(((X.isDG j).part (n - s)).prodMap ((Y.isDG j).part (n - t))).toAddMonoidHom, fun i x m => by
      by_cases h : i = n <;> simp [(X.isDG j).part_apply _ m.1, (Y.isDG j).part_apply _ m.2, h]⟩⟩

theorem two_good {s t δ a b c e} (h : 0 ≤ s ∧ 0 ≤ t) : (two X Y s t δ a b c e).Good := fun j =>
  ⟨fun _ _ _ m => Prod.ext (of_neg m.1) (of_neg m.2), fun S h x => Prod.fst_add_snd x ▸ S.add_mem
    (of_parts (X.isDG j) (S.comap (.inl _ _)) fun n => h (n + s) ⟨mem_cast (IsDifferentialGraded.part_mem _ _ _), zero_mem _⟩)
    (of_parts (Y.isDG j) (S.comap (.inr _ _)) fun n => h (n + t) ⟨zero_mem _, mem_cast (IsDifferentialGraded.part_mem _ _ _)⟩)⟩

abbrev both (X Y : Cx p J) : Cx p J := (two X Y 0 0 (fun _ x => (d x.1, d x.2)) (by simp) (by simp [dd]) (by simp [Cx.d_map])
  fun _ _ _ a b => ⟨d_mem a, d_mem b⟩).cx (two_good (by omega))

def fst : DegreeZeroChainMap₂ (both X Y) X := ⟨fun _ => .fst _ _, fun m => mem_cast m.1, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
def snd : DegreeZeroChainMap₂ (both X Y) Y := ⟨fun _ => .snd _ _, fun m => mem_cast m.2, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
def DegreeZeroChainMap₂.pair (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ X Z) : DegreeZeroChainMap₂ X (both Y Z) := ⟨fun j => (f.f j).prod (g.f j), fun m => ⟨mem_cast (f.mem m), mem_cast (g.mem m)⟩,
  fun _ _ _ _ => Prod.ext (f.nat _ _ _ _) (g.nat _ _ _ _), fun _ _ => Prod.ext (f.comm _ _) (g.comm _ _)⟩

abbrev cone (f : DegreeZeroChainMap₂ X Y) : Cx p J := (two X Y 1 0 (fun j x => (-d x.1, f.f j x.1 + d x.2)) (fun _ _ _ => by ext <;> simp <;> abel)
  (by simp [dd, f.comm]) (by simp [Cx.d_map, f.nat])
  fun _ _ _ a b => ⟨neg_mem (d_mem a), add_mem (mem_cast (f.mem a)) (d_mem b)⟩).cx (two_good (by omega))

theorem cone_d (f : DegreeZeroChainMap₂ X Y) {j} (x : X.M j × Y.M j) : ((cone f).dg j).d x = (-d x.1, f.f j x.1 + d x.2) := rfl

def inr (f : DegreeZeroChainMap₂ X Y) : DegreeZeroChainMap₂ Y (cone f) := ⟨fun _ => .inr _ _, fun m => ⟨zero_mem _, mem_cast m⟩, by simp, fun _ _ => (cone_d f _).trans (by simp)⟩

def coneMap (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ Y Z) : DegreeZeroChainMap₂ (cone f) (cone (f.comp g)) := ⟨fun j => .prodMap (.id _) (g.f j), fun m => ⟨m.1, g.mem m.2⟩,
  fun _ _ _ _ => Prod.ext rfl (g.nat _ _ _ _), fun _ _ => by rw [cone_d, cone_d]; simp [DegreeZeroChainMap₂.comp, g.comm]⟩

def coneDesc (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ Y Z) (h : ∀ j x, g.f j (f.f j x) = 0) : DegreeZeroChainMap₂ (cone f) Z := ⟨fun j => (g.f j).comp (.snd _ _),
  fun m => mem_cast (g.mem m.2), fun _ _ _ _ => g.nat _ _ _ _, fun _ _ => by rw [cone_d]; simp [h, g.comm]⟩

theorem IsShortExactComplexes₂.qis {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} (s : IsShortExactComplexes₂ f g) (h j) : @IsQuasiIsomorphism _ _ _ ((cone f).dg j) _ _ ((coneDesc f g h).f j) := by
  let _ := (cone f).dg j
  refine ⟨fun x z a (b : d z = g.f j x.2) => ?_, fun z a => ?_⟩ <;> obtain ⟨y, rfl⟩ := s.surj j z
  · obtain ⟨w, hw⟩ := (s.exact j (x.2 - d y)).1 (by simp [← b, g.comm])
    have : f.f j x.1 = -d x.2 := eq_neg_of_add_eq_zero_left (congrArg Prod.snd a)
    exact ⟨(w, y), (cone_d f _).trans (Prod.ext (s.inj j (by simp [← f.comm, hw, this, dd])) (by simp [hw]))⟩
  · obtain ⟨w, hw⟩ := (s.exact j (-d y)).1 (by simp [a, ← g.comm])
    exact ⟨(w, y), 0, (cone_d f _).trans (Prod.ext (s.inj j (by simp [← f.comm, hw, dd])) (by simp [hw])), by simp [coneDesc]⟩

theorem exists_fib (f : DegreeZeroChainMap₂ X Y) : ∃ (E : Cx p J) (q : DegreeZeroChainMap₂ E X) (h : ∀ j, E.M j →+ Y.M j), IsNat (𝟭 J) E Y 1 (fun j => h j) ∧
    (∀ j e, h j (d e) = f.f j (q.f j e) - d (h j e)) ∧ (∀ j e e', q.f j e = q.f j e' → h j e = h j e' → e = e') ∧
    ∀ j n, 0 ≤ n → ∀ x ∈ DifferentialGrading.X n, ∀ y ∈ DifferentialGrading.X (n + 1), (n = 0 → f.f j x = d y) → ∃ e, q.f j e = x ∧ h j e = y := by
  obtain ⟨E, ι, inj, hd, hm, mem, su⟩ := Pre.exists_trunc p (two X Y 0 (-1) (fun j x => (d x.1, f.f j x.1 - d x.2))
    (fun _ _ _ => by simp; abel) (by simp [dd, f.comm]) (by simp [Cx.d_map, f.nat])
    fun _ _ _ a b => ⟨d_mem a, sub_mem (mem_cast (f.mem a)) (d_mem b)⟩)
  refine ⟨E, ⟨fun j => .comp (.fst _ _) (ι j), fun m => mem_cast (mem.1 m).1, fun _ _ _ _ => congrArg Prod.fst (hm _ _ _ _),
    fun _ _ => (congrArg Prod.fst (hd _ _)).symm⟩, fun j => .comp (.snd _ _) (ι j), ⟨fun j _ _ => congrArg Prod.snd ((ι j).map_add _ _),
    fun _ _ _ m => mem_cast (mem.1 m).2, fun _ _ => congrArg Prod.snd (hm _ _ _ _)⟩, fun _ _ => congrArg Prod.snd (hd _ _),
    fun j _ _ a b => inj j (Prod.ext a b), fun j n l x a y b c => ?_⟩
  exact (su j n (x, y) ⟨mem_cast a, mem_cast b⟩ (fun _ => by omega) fun _ =>
    Prod.ext (of_neg (d_mem a rfl)) (sub_eq_zero.2 (c (by omega)))).imp fun _ => Prod.ext_iff.1

open Finsupp in
theorem exists_sum (X : Cx p J) : ∃ (S : Cx p J) (ι : ℕ → DegreeZeroChainMap₂ X S) (e : ∀ j, (ℕ →₀ X.M j) ≃ₗ[ZMod p] S.M j),
    ∀ j k x, e j (single k x) = (ι k).f j x := by
  let P : Pre fun j => ℕ →₀ X.M j := ⟨⟨fun φ => mapRange.addMonoidHom (X.map φ), fun _ _ => ext fun _ => X.map_id _ _,
    fun _ _ _ => ext fun _ => X.map_comp _ _ _⟩, fun _ => mapRange.addMonoidHom d,
    fun j n => .comap coeFnAddHom (.pi .univ fun _ => DifferentialGrading.X n), fun _ _ => ext fun _ => dd X _,
    fun j n x m i h => d_mem (m i h), fun _ _ _ _ => ext fun _ => X.d_map _ _, fun _ _ φ n x m i h => map_mem _ φ (m i h),
    fun j n => ⟨mapRange.addMonoidHom ((X.isDG j).part n).toAddMonoidHom, fun _ _ m => ext fun i =>
      ((X.isDG j).part_apply n (m i trivial)).trans (by split_ifs <;> rfl)⟩⟩
  have mem k {j n x} (m : x ∈ DifferentialGrading.X n) : single k x ∈ P.gr j n := fun i _ => by
    by_cases h : k = i <;> simp [h, m]
  have : P.Good := fun j => ⟨fun n l x m => ext fun i => of_neg (m i trivial), fun S h x => x.sum_single ▸ sum_mem fun k _ =>
    of_parts (X.isDG j) (S.comap (singleAddHom k)) fun n => h n (mem k (IsDifferentialGraded.part_mem _ _ _))⟩
  exact ⟨P.cx this, fun k => ⟨fun _ => singleAddHom k, mem k, fun _ _ φ _ => (mapRange_single (hf := (X.map φ).map_zero)).symm,
    fun j _ => mapRange_single (hf := (d (M := X.M j)).map_zero)⟩, fun _ => .refl _ _, fun _ _ _ => rfl⟩

variable [StableData p]

abbrev DegreeZeroChainMap₂.Sp (f : DegreeZeroChainMap₂ X Y) (a : Lift X) (b : Lift Y) : Prop := Sph (𝟭 J) a b 0 fun j => f.f j

variable (p J) in
structure Basic : Prop where
  pi {ι : Type} {X : ι → Cx p J} {P} {π : ∀ i, DegreeZeroChainMap₂ P (X i)} (a : ∀ i, Lift (X i)) : IsPi X P (fun i j => (π i).f j) →
    ∃ b, (∀ i, (π i).Sp b (a i)) ∧ ∀ (T : Cx p J) (t) (f : DegreeZeroChainMap₂ T P), (∀ i, (f.comp (π i)).Sp t (a i)) → f.Sp t b
  coker {X Y Z : Cx p J} {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} {a b} : IsShortExactComplexes₂ f g → f.Sp a b → ∃ c, g.Sp b c
  ker {X Y Z : Cx p J} {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} {b c} : IsShortExactComplexes₂ f g → g.Sp b c → ∃ a, f.Sp a b

end ArtinAllFields.SphereSpectrum.Pat.Ops
