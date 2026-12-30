import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.MooreDefs
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace Moore
variable {G G' : SimplicialGroup} {n : ℕ} {k l : SimplexCategory}

abbrev sx (α : k ⟶ l) : (SSet.stdSimplex.{0}.obj l).obj (op k) := SSet.stdSimplex.objEquiv.symm α

def Miss (j : Fin (n + 1)) (α : k ⟶ ⦋n⦌) : Prop := ∀ a, α.toOrderHom a ≠ j

lemma mem_horn {i : Fin (n + 1)} {α : k ⟶ ⦋n⦌} : sx α ∈ (SSet.horn n i).obj _ ↔ ∃ j, j ≠ i ∧ Miss j α := by
  obtain ⟨k⟩ := k
  rw [SSet.mem_horn_iff_notMem_range]; simp [Miss]

lemma mem_bd {α : k ⟶ ⦋n⦌} : sx α ∈ (SSet.boundary n).obj _ ↔ ∃ j, Miss j α := by
  obtain ⟨k⟩ := k
  rw [SSet.mem_boundary_iff_notMem_range]; simp [Miss]

lemma miss_iff {j : Fin (n + 2)} {α : k ⟶ ⦋n + 1⦌} : Miss j α ↔ ∃ θ, α = θ ≫ SimplexCategory.δ j :=
  ⟨SimplexCategory.eq_comp_δ_of_not_surjective' α j, by rintro ⟨θ, rfl⟩ a; exact Fin.succAbove_ne _ _⟩

lemma miss_δ (j : Fin (n + 2)) : Miss j (SimplexCategory.δ j) := fun _ => Fin.succAbove_ne _ _

lemma δ_mem_horn {α : k ⟶ ⦋n⦌} : sx (α ≫ SimplexCategory.δ 0) ∈ (SSet.horn (n + 1) 0).obj _ ↔ sx α ∈ (SSet.boundary n).obj _ := by
  rw [mem_horn, mem_bd, Fin.exists_fin_succ]
  simp [Miss, SimplexCategory.δ]

lemma δ_mem_horn' {k} (a : (Δ[n] : SSet.{0}).obj k) :
    (SSet.stdSimplex.δ 0).app k a ∈ (SSet.horn (n + 1) 0).obj _ ↔ a ∈ (SSet.boundary n).obj _ := δ_mem_horn (α := a.down)

lemma mem_bd_succ {α : k ⟶ ⦋n + 1⦌} :
    sx α ∈ (SSet.boundary (n + 1)).obj _ ↔ sx α ∈ (SSet.horn (n + 1) 0).obj _ ∨ ∃ θ, α = θ ≫ SimplexCategory.δ 0 := by
  rw [mem_horn, mem_bd, ← miss_iff]
  grind

lemma mem_bd_succ' {k} (a : (Δ[n + 1] : SSet.{0}).obj k) :
    a ∈ (SSet.boundary (n + 1)).obj _ ↔ a ∈ (SSet.horn (n + 1) 0).obj _ ∨ ∃ b, (SSet.stdSimplex.δ 0).app k b = a :=
  (mem_bd_succ (α := a.down)).trans (or_congr Iff.rfl
    ⟨fun ⟨θ, h⟩ => ⟨sx θ, congrArg sx h.symm⟩, fun ⟨b, h⟩ => ⟨b.down, congrArg ULift.down h.symm⟩⟩)

lemma horn_le (n : ℕ) : SSet.horn.{0} (n + 1) 0 ≤ SSet.boundary (n + 1) := fun _ a h => (mem_bd_succ' a).2 (.inl h)

lemma map_map {m : SimplexCategory} (θ : k ⟶ l) (α : l ⟶ m) (x : G.obj (op m)) : G.map θ.op (G.map α.op x) = G.map (θ ≫ α).op x := by
  simp

lemma app_map (f : G ⟶ G') {k l} (θ : k ⟶ l) (x : G.obj k) : f.app l (G.map θ x) = G'.map θ (f.app k x) :=
  ConcreteCategory.congr_hom (f.naturality θ) x

def TrivOn (A : (Δ[n] : SSet.{0}).Subcomplex) (x : G.obj (op ⦋n⦌)) : Prop := ∀ k (α : k ⟶ ⦋n⦌), sx α ∈ A.obj _ → G.map α.op x = 1

lemma triv_of_miss {j : Fin (n + 2)} {α : k ⟶ ⦋n + 1⦌} (h : Miss j α) {x} (hx : G.δ j x = 1) : G.map α.op x = 1 := by
  obtain ⟨θ, rfl⟩ := miss_iff.1 h
  rw [← map_map]; exact (congrArg _ hx).trans (map_one _)

lemma isCycle_iff {x : G.obj (op ⦋n⦌)} : IsCycle x ↔ TrivOn (SSet.boundary n) x := by
  cases n
  · simp [TrivOn]
  · exact ⟨fun h k α hα => (mem_bd.1 hα).elim fun j hj => triv_of_miss hj (h j), fun h j => h _ _ (mem_bd.2 ⟨j, miss_δ j⟩)⟩

lemma bounds_iff {x : G.obj (op ⦋n⦌)} {y} : Bounds y x ↔ G.δ 0 y = x ∧ TrivOn (SSet.horn (n + 1) 0) y := by
  refine and_congr_right fun _ => ⟨fun h k α hα => ?_, fun h j => h _ _ (mem_horn.2 ⟨j.succ, j.succ_ne_zero, miss_δ _⟩)⟩
  obtain ⟨j, h0, hj⟩ := mem_horn.1 hα
  obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero h0
  exact triv_of_miss hj (h j)

abbrev Part (A : (Δ[n] : SSet.{0}).Subcomplex) (G : SimplicialGroup) : Type := Maps (⊥ : A.toSSet.Subcomplex) G

section
variable {A : (Δ[n] : SSet.{0}).Subcomplex}

def ev (α : k ⟶ ⦋n⦌) (h : sx α ∈ A.obj _) : Part A G →* G.obj (op k) where
  toFun φ := φ.1 _ ⟨sx α, h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma part_ext {φ ψ : Part A G} (h : ∀ k (α : k ⟶ ⦋n⦌) h, ev α h φ = ev α h ψ) : φ = ψ := Maps.ext fun _ b => h _ b.1.down b.2

lemma map_ev (θ : k ⟶ l) (α : l ⟶ ⦋n⦌) (h : sx α ∈ A.obj _) (φ : Part A G) :
    G.map θ.op (ev α h φ) = ev (θ ≫ α) (A.map θ.op h) φ := (φ.2.1 _ _ θ.op _).symm

variable (A) in
def res : G.obj (op ⦋n⦌) →* Part A G where
  toFun x := Maps.ofHom (A.ι ≫ SSet.yonedaEquiv.symm x) fun _ _ h => h.elim
  map_one' := part_ext fun _ α _ => map_one (G.map α.op).hom
  map_mul' _ _ := part_ext fun _ α _ => map_mul (G.map α.op).hom _ _

@[simp] lemma ev_res (α : k ⟶ ⦋n⦌) (h : sx α ∈ A.obj _) (x : G.obj (op ⦋n⦌)) : ev α h (res A x) = G.map α.op x := rfl

lemma map_res (f : G ⟶ G') (x : G.obj (op ⦋n⦌)) : Maps.map f (res A x) = res A (f.app _ x) := part_ext fun _ α _ => app_map f α.op x
end

lemma exists_retr {i j : Fin (n + 1)} (h : j ≠ i) : ∃ r : ⦋n⦌ ⟶ ⦋n⦌, (∀ a, a ≠ j → r.toOrderHom a = a) ∧
    Nat.dist (r.toOrderHom j) i < Nat.dist j i := by
  obtain ⟨t, ht, ht'⟩ : ∃ t : Fin (n + 1), (t.1 = j + 1 ∨ t.1 + 1 = j) ∧ Nat.dist t i < Nat.dist j i := by
    rcases h.lt_or_gt with h | h
    · exact ⟨⟨j + 1, by omega⟩, by simp, by simp only [Nat.dist]; omega⟩
    · exact ⟨⟨j - 1, by omega⟩, by simp only; omega, by simp only [Nat.dist]; omega⟩
  refine ⟨SimplexCategory.mkHom ⟨fun a => if a = j then t else a, fun a b hab => ?_⟩, fun a ha => if_neg ha, by simpa using ht'⟩
  dsimp only; split_ifs <;> omega

theorem moore {A : (Δ[n] : SSet.{0}).Subcomplex} (i : Fin (n + 1)) (hA : SSet.horn n i ≤ A) (φ : Part A G) (T : Subgroup (G.obj (op ⦋n⦌)))
    (hT : ∀ r : ⦋n⦌ ⟶ ⦋n⦌, ∀ y ∈ T, G.map r.op y ∈ T) (hφ : ∀ r h, ev r h φ ∈ T) :
    ∃ y ∈ T, ∀ k (α : k ⟶ ⦋n⦌) h, sx α ∈ (SSet.horn n i).obj _ → G.map α.op y = ev α h φ := by
  suffices ∀ S : Finset (Fin (n + 1)), i ∉ S → ∃ y ∈ T, ∀ j ∈ S, ∀ k (α : k ⟶ ⦋n⦌) h, Miss j α → G.map α.op y = ev α h φ by
    obtain ⟨y, hy, h⟩ := this {i}ᶜ (by simp)
    refine ⟨y, hy, fun k α _ hα => ?_⟩
    obtain ⟨j, h0, hj⟩ := mem_horn.1 hα
    exact h j (by simpa) k α _ hj
  intro S
  refine Finset.induction_on_min_value (fun j : Fin (n + 1) => Nat.dist j i) S (fun _ => ⟨1, one_mem _, by simp⟩) ?_
  intro j S _ hmin ih hi
  obtain ⟨y, hy, h⟩ := ih (by grind)
  have hji : j ≠ i := by grind
  obtain ⟨r, hr, hd⟩ := exists_retr hji
  have hrA : sx r ∈ A.obj _ := hA _ (mem_horn.2 ⟨j, hji, fun a => by grind⟩)
  refine ⟨y * (G.map r.op y)⁻¹ * ev r hrA φ, mul_mem (mul_mem hy (inv_mem (hT r y hy))) (hφ _ _), fun j' hj' k α hα hm => ?_⟩
  rw [map_mul, map_mul, map_inv, map_map, map_ev]
  rcases Finset.mem_insert.1 hj' with rfl | hj'
  · have : α ≫ r = α := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => hr _ (hm a)))
    simp only [this, mul_inv_cancel, one_mul]
  · rw [← h j' hj' k (α ≫ r), inv_mul_cancel_right, h j' hj' k α hα hm]
    intro a
    have := hm a
    have := hmin j' hj'
    change r.toOrderHom (α.toOrderHom a) ≠ j'
    grind

theorem mem_range (f : G ⟶ G') (hf : ∀ n (y : G'.obj (op ⦋n + 1⦌)), TrivOn (SSet.horn (n + 1) 0) y → ∃ x, f.app _ x = y)
    (y : G'.obj (op ⦋n⦌)) (hy : ∀ v : ⦋0⦌ ⟶ ⦋n⦌, ∃ x, f.app _ x = G'.map v.op y) : ∃ x, f.app _ x = y := by
  induction n
  case zero => simpa using hy (𝟙 _)
  case succ n ih =>
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := moore 0 le_rfl (res _ y) (f.app _).hom.range (by rintro r _ ⟨x, rfl⟩; exact ⟨_, app_map f r.op x⟩) (by
    intro r hr
    obtain ⟨j, -, hj⟩ := mem_horn.1 hr
    obtain ⟨θ, rfl⟩ := miss_iff.1 hj
    obtain ⟨x, hx⟩ := ih (G'.map (SimplexCategory.δ j).op y) fun v => by rw [map_map]; exact hy _
    exact ⟨_, (app_map f θ.op x).trans (by rw [hx, map_map]; rfl)⟩)
  obtain ⟨x', hx'⟩ := hf n (y / f.app _ x) fun k α hα => by rw [map_div, div_eq_one]; exact (h k α hα hα).symm
  exact ⟨x' * x, by simp [hx']⟩

theorem exists_ext {B B' : SSet.{0}} (u : B' ⟶ B) (hu : ∀ k, Function.Injective (u.app k)) (A C : B.Subcomplex)
    (hC : ∀ k, ∀ b ∈ C.obj k, b ∈ A.obj k ∨ ∃ b', u.app k b' = b) (φ : Maps (A.preimage u) G) :
    ∃ ψ : Maps (A.preimage C.ι) G, ∀ k b h, ψ.1 k ⟨u.app k b, h⟩ = φ.1 k b := by
  have h1 k b (hb : b ∈ A.obj k) : Function.extend (u.app k) (φ.1 k) 1 b = 1 := by
    by_cases h : ∃ b', u.app k b' = b
    · obtain ⟨b, rfl⟩ := h
      rw [(hu k).extend_apply]; exact φ.2.2 k b hb
    · exact Function.extend_apply' _ _ _ h
  refine ⟨⟨fun k b => Function.extend (u.app k) (φ.1 k) 1 b.1, ?_, fun k b => h1 k b.1⟩, fun k b _ => (hu k).extend_apply _ _ _⟩
  rintro k l θ ⟨b, hb⟩
  change Function.extend (u.app l) (φ.1 l) 1 (B.map θ b) = G.map θ (Function.extend (u.app k) (φ.1 k) 1 b)
  rcases hC k b hb with h | ⟨b, rfl⟩
  · rw [h1 k b h, h1 l _ (A.map θ h), map_one]
  · rw [← NatTrans.naturality_apply, (hu k).extend_apply, (hu l).extend_apply, φ.2.1]

def KerFill (f : G ⟶ G') (A : (Δ[n] : SSet.{0}).Subcomplex) : Prop := ∀ φ : Part A G, Maps.map f φ = 1 → ∃ y, f.app _ y = 1 ∧ res A y = φ

lemma moore_ker (f : G ⟶ G') {A : (Δ[n] : SSet.{0}).Subcomplex} (i : Fin (n + 1)) (hA : SSet.horn n i ≤ A) (φ : Part A G)
    (hφ : Maps.map f φ = 1) : ∃ y, f.app _ y = 1 ∧ ∀ k (α : k ⟶ ⦋n⦌) h, sx α ∈ (SSet.horn n i).obj _ → G.map α.op y = ev α h φ :=
  moore i hA φ (f.app _).hom.ker (fun r y hy => (app_map f r.op y).trans ((congrArg _ hy).trans (map_one _))) fun r h => congrArg (ev r h) hφ

lemma kerFill_horn (f : G ⟶ G') (i : Fin (n + 1)) : KerFill f (SSet.horn n i) := fun φ hφ =>
  (moore_ker f i le_rfl φ hφ).imp fun _ h => ⟨h.1, part_ext fun k α hα => h.2 k α hα hα⟩

lemma kerFill_zero (f : G ⟶ G') : KerFill f (SSet.boundary 0) := fun _ _ => ⟨1, map_one _, part_ext fun k α hα => by simp at hα⟩

lemma kerFill_succ (f : G ⟶ G') : KerFill f (SSet.boundary (n + 1)) ↔ KerExactAt f n := by
  have h0 : sx (SimplexCategory.δ 0) ∈ (SSet.boundary (n + 1)).obj _ := mem_bd.2 ⟨0, miss_δ 0⟩
  constructor
  · intro h x hx hc
    obtain ⟨ψ, hψ⟩ := exists_ext (G := G) (SSet.stdSimplex.δ (0 : Fin (n + 2))) (fun k => (mono_iff_injective _).1 inferInstance)
      (SSet.horn (n + 1) 0) (SSet.boundary (n + 1)) (fun k b => (mem_bd_succ' b).1)
      (Maps.ofHom (SSet.yonedaEquiv.symm x) fun k b hb => isCycle_iff.1 hc _ b.down ((δ_mem_horn' b).1 hb))
    obtain ⟨y, hy, e⟩ := h ⟨ψ.1, ψ.2.1, fun _ _ h => h.elim⟩ (Maps.ext (by
      rintro k ⟨b, hb⟩
      change f.app k (ψ.1 k ⟨b, hb⟩) = 1
      rcases (mem_bd_succ' b).1 hb with h | ⟨b, rfl⟩
      · rw [ψ.2.2 k ⟨b, hb⟩ h, map_one]
      · rw [hψ]; exact (app_map f b.down.op x).trans (by rw [hx, map_one])))
    refine ⟨y, hy, bounds_iff.2 ⟨?_, fun k α hα => (congrArg (ev α (horn_le n _ hα)) e).trans (ψ.2.2 _ _ hα)⟩⟩
    have h1 := mem_bd_succ.2 (.inr ⟨𝟙 ⦋n⦌, rfl⟩)
    have : G.map (𝟙 _ ≫ SimplexCategory.δ 0).op y = G.map (𝟙 _) x := (congrArg (ev _ h1) e).trans (hψ _ (sx (𝟙 _)) h1)
    simpa [SimplicialObject.δ] using this
  · intro h φ hφ
    obtain ⟨y, hy, e⟩ := moore_ker f 0 (horn_le n) φ hφ
    have h1 : Maps.map f (φ / res _ y) = 1 := by rw [map_div, hφ, map_res, hy, map_one, div_one]
    obtain ⟨z, hz, hb⟩ := h (ev _ h0 (φ / res _ y)) (congrArg (ev _ h0) h1) (isCycle_iff.2 fun k α hα => by
      rw [map_ev, map_div, ev_res, div_eq_one]; exact (e _ _ _ (δ_mem_horn.2 hα)).symm)
    refine ⟨z * y, by simp [hy, hz], part_ext fun k α hα => ?_⟩
    rw [ev_res, map_mul]
    rcases mem_bd_succ.1 hα with h | ⟨θ, rfl⟩
    · rw [(bounds_iff.1 hb).2 k α h, one_mul, e k α hα h]
    · rw [← map_map _ _ z, show G.map (SimplexCategory.δ 0).op z = _ from hb.1, map_ev, map_div, ev_res, div_mul_cancel]

lemma lift_iff (f : G ⟶ G') (A : (Δ[n] : SSet.{0}).Subcomplex) (hf : Function.Surjective (f.app (op ⦋n⦌))) :
    HasLiftingProperty A.ι (SimplicialGroup.toSSet.map f) ↔ KerFill f A := by
  constructor
  · intro _ φ hφ
    have sq : CommSq (Maps.toHom φ) A.ι (SimplicialGroup.toSSet.map f) (Maps.toHom (1 : Maps ⊥ G')) := ⟨congrArg Maps.toHom hφ⟩
    refine ⟨SSet.yonedaEquiv sq.lift, congrArg SSet.yonedaEquiv sq.fac_right, Maps.ext fun k b => ?_⟩
    change (A.ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv sq.lift)).app k b = _
    rw [Equiv.symm_apply_apply, sq.fac_left]; rfl
  · refine fun h => ⟨fun {a b} sq => ?_⟩
    obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
    obtain ⟨x, rfl⟩ := hf b
    obtain ⟨y, hy, e⟩ := h (Maps.ofHom (A := ⊥) a (fun _ _ h => h.elim) / res A x) (by
      rw [map_div, div_eq_one, map_res]; exact Maps.ext fun k b => congrArg (fun t => t.app k b) sq.w)
    rw [eq_div_iff_mul_eq', ← map_mul] at e
    refine ⟨⟨⟨SSet.yonedaEquiv.symm (y * x), congrArg Maps.toHom e, ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (show f.app _ (y * x) = f.app _ x by simp [hy])

end Moore
end ArtinAllFields.GammaSpaceModel
