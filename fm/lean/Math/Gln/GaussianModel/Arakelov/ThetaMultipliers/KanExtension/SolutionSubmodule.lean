import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.Regularity
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.Endomorphisms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open CategoryTheory Pres

variable {G B Λ : Type} [AddCommGroup G] [Ring B] [Ring Λ] {𝒯 : Graded G B} {r : ℕ} (ξ : 𝒯.Axes r) (H : G) (T : 𝒯.Mod Λ) {S : 𝒯.Mod Λ} {a b : G}

def tors : T.Sub := .of (fun a => ⨅ (b) (_ : b - H ∈ ξ.cone) (f ∈ 𝒯.deg (b - a)), (T.act a b f).ker) fun a b f h m => by
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact fun k c l g p => (T.act_act h p m).trans (k c l _ (Graded.mul_mem h p))

theorem mem_tors {m} : m ∈ tors ξ H T a ↔ ∀ b, b - H ∈ ξ.cone → ∀ f ∈ 𝒯.deg (b - a), T.act a b f m = 0 := by simp [tors]

variable {T} in
def reduce (φ : S.Hom T) : (tors ξ H S).quot.Hom (tors ξ H T).quot := (tors ξ H S).desc ((tors ξ H T).proj.comp φ) fun _ _ h =>
  (Submodule.Quotient.mk_eq_zero _).2 <| (mem_tors ..).2 fun b l f k => by rw [← φ.comm, (mem_tors ..).1 h b l f k, map_zero]

theorem tors_eq_zero {N : ℕ} (h : ∀ a ∈ ξ.ball N, ∀ m, (∀ j, T.act a (a + ξ.unit) (ξ.form j) m = 0) → m = 0) (k : ℕ) :
    ∀ a ∈ ξ.window (-N) (N - k), a + k • ξ.unit - H ∈ ξ.cone → ∀ m ∈ tors ξ H T a, m = 0 := by
  induction k with
  | zero => exact fun a _ l m t => by simpa using (mem_tors ..).1 t a (by simpa using l) 1 (Graded.cast 𝒯.one_mem)
  | succ k ih => exact fun a w l m t => h a (Graded.Axes.widen w) m fun j => ih _ (Graded.Axes.move w 1) (Set.mem_of_eq_of_mem (by module) l) _ ((tors ξ H T).mem _ _ t)

def top : Steps ξ ⟨.id B, id⟩ T where
  obj P := ⟨⟨⟨{k | ∀ {μ : Type} {b : μ → G} {g}, g ∈ P.null b → mat T _ b g k = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  solves h := h
  mem g h _ _ _ n := (mat_mat T (maps_val g) n.1 _).trans (h (val_mul_mem g n))

theorem closed_top : Closed (top ξ (tors ξ H T).quot) H := fun P k h μ b g n => funext fun j => by
  obtain ⟨m, e⟩ := Submodule.mkQ_surjective _ (mat (tors ξ H T).quot _ b g k j)
  refine e.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ((mem_tors ..).2 fun c l f p => ?_))
  have q : Matrix.replicateCol Unit (g · j) ∈ P.null fun _ => b j :=
    ⟨fun i _ => n.1 i j, fun s => (n.2 s).mono fun _ ⟨u, p, q⟩ => ⟨.replicateCol _ (u · j), fun i _ => p i j, Matrix.ext fun i _ => congr($q i j)⟩⟩
  have o : Maps 𝒯 (fun _ : Unit => b j) (fun _ : Unit => c) (.of fun _ _ => f) := fun _ _ => p
  have := congrFun ((mat_mat (tors ξ H T).quot q.1 o k).trans (h c l _ (Pres.mul_mem q o))) ()
  rw [mat_apply, Fintype.sum_unique, mat_apply] at this
  rw [mat_apply] at e
  simpa using (mem_tors ..).1 ((Submodule.Quotient.mk_eq_zero _).1 ((congrArg ((tors ξ H T).quot.act _ c f) e).trans this)) c l 1 (Graded.cast 𝒯.one_mem)

variable {ξ} (𝒢 : Probes ξ) (X : Pres ξ)

def pure : Submodule Λ (∀ i, T (X.src i)) :=
  (Submodule.subtype _ ∘ₗ (top ξ (tors ξ H T).quot).value 𝒢 X).range.comap (.pi fun i => (tors ξ H T).proj _ ∘ₗ .proj i)

variable {H T 𝒢 X} {Y : Pres ξ}

theorem mem_pure {m} : m ∈ pure H T 𝒢 X ↔ ∃ P, 𝒢.good P ∧ ∃ (g : P ⟶ X) (k : _), ((top ξ (tors ξ H T).quot).map g k).1 = fun i => (tors ξ H T).proj _ (m i) := by
  refine ⟨fun ⟨c, e⟩ => ?_, fun ⟨P, p, g, k, e⟩ => ⟨_, (congrArg Subtype.val (Steps.value_cls _ p g k)).trans e⟩⟩
  obtain ⟨P, p, g, k, rfl⟩ := Steps.exists_cls _ c
  exact ⟨P, p, g, k, (congrArg Subtype.val (Steps.value_cls _ p g k)).symm.trans e⟩

theorem mat_mem_pure {m} (h : m ∈ pure H T 𝒢 X) (f : X ⟶ Y) : mat T _ _ (val f) m ∈ pure H T 𝒢 Y := by
  obtain ⟨P, p, g, k, e⟩ := mem_pure.1 h
  exact mem_pure.2 ⟨P, p, g ≫ f, k, by rw [← Steps.map_map, Steps.coe_map, e]; exact funext fun _ => (hom_mat ..).symm⟩

theorem hom_mem_pure {m} (h : m ∈ pure H S 𝒢 X) (φ : S.Hom T) : (fun i => φ _ (m i)) ∈ pure H T 𝒢 X := by
  obtain ⟨P, p, g, k, e⟩ := mem_pure.1 h
  exact mem_pure.2 ⟨P, p, g, ⟨fun i => reduce ξ H φ _ (k.1 i), fun n => funext fun j => by rw [← hom_mat, k.2 n]; exact map_zero _⟩,
    funext fun j => (hom_mat ..).symm.trans (congrArg (reduce ξ H φ _) (congrFun e j))⟩

theorem pure_free (p : 𝒢.good X) (h : ∀ b, b - H ∈ ξ.cone → ∀ u ∈ X.null fun _ : Unit => b, u = 0) (m) : m ∈ pure H T 𝒢 X :=
  mem_pure.2 ⟨X, p, 𝟙 _, ⟨_, closed_top ξ H T _ _ fun b l u n => by rw [h b l u n]; exact mat_zero ..⟩, congrArg Subtype.val (Steps.map_id ..)⟩

theorem rel_mem_tors {m} (h : m ∈ pure H T 𝒢 X) (j) : mat T _ X.tgt X.rel m j ∈ tors ξ H T _ := by
  obtain ⟨P, -, g, k, e⟩ := mem_pure.1 h
  exact (Submodule.Quotient.mk_eq_zero _).1 ((hom_mat (tors ξ H T).proj m j).trans (e ▸ congrFun ((Steps.map _ g k).2 X.rel_mem) j))

theorem exact_pure (exact : ((top ξ (tors ξ H T).quot).push 𝒢 (total X a)).ker ≤ (Steps.push _ 𝒢 (total X a)).range)
    (inj : ∀ U, Function.Injective ((top ξ (tors ξ H T).quot).value 𝒢 (X.twist (ξ.from a U)))) (free : ∀ U i, ∀ m ∈ tors ξ H T (ξ.from a U + X.src i), m = 0)
    {z : ∀ U, _} (m : ∀ U, z U ∈ pure H T 𝒢 (X.twist (ξ.from a U))) (e : ∀ i, T.koszul ξ.form (ξ.from a · + X.src i) (z · i) = 0) :
    ∃ y : ∀ U, _, (∀ U, y U ∈ pure H T 𝒢 (X.twist (ξ.from a U))) ∧ ∀ i, T.koszul ξ.form (ξ.from a · + X.src i) (y · i) = (z · i) := by
  let Φ := top ξ (tors ξ H T).quot
  let η : Monomials 𝒯 ⟨(𝒯.deg · |>.comap (Subring.center B).subtype.toAddMonoidHom), 𝒯.one_mem, 𝒯.mul_mem'⟩ := ⟨.id _, id⟩
  let s (j) : Subring.center B := ⟨ξ.form j, Subring.mem_center_iff.2 (ξ.central j · |>.symm)⟩
  have key {M : ∀ U, Φ.Kan 𝒢 (X.twist (ξ.from a U))} {z : ∀ U i, T (ξ.from a U + X.src i)} (h : ∀ U i, (Φ.value 𝒢 _ (M U)).1 i = (tors ξ H T).proj _ (z U i)) (U i) :
      (Φ.value 𝒢 _ ((Φ.toric 𝒢 X η).koszul s (ξ.from a) M U)).1 i = (tors ξ H T).proj _ (T.koszul ξ.form (ξ.from a · + X.src i) (z · i) U) := by
    simp only [Graded.Mod.koszul_apply, map_sum, map_zsmul, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j k => congrArg (RamanujanBound.Koszul.sign j U • ·) (?_ : (Φ.value 𝒢 _ _).1 i = _)
    obtain ⟨P, p, g, v, w⟩ := Φ.exists_cls (M (U.erase j))
    rw [Graded.Mod.Hom.comm, ← h, dite_eq_left (by exact form_mem a k), ← w, Φ.push_cls, Φ.value_cls p, Φ.value_cls p, ← Φ.map_map, Φ.coe_map, mat_apply,
      Fintype.sum_eq_single i fun l n => ?_]
    · exact congrArg ((tors ξ H T).quot.act _ _ · _) (Matrix.diagonal_apply_eq (fun _ => ξ.form j) i)
    · exact (congrArg ((tors ξ H T).quot.act _ _ · _) (Matrix.diagonal_apply_ne (fun _ => ξ.form j) n)).trans (Graded.Mod.act_zero _)
  choose M h using m
  obtain ⟨N, w⟩ := koszulExact X a Φ exact η s (fun j => ⟨ξ.mem j, rfl⟩) (x := M) <| funext fun U => (injective_iff_map_eq_zero _).1 (inj U) _ <|
    Subtype.ext <| funext fun i => (key (z := z) (congrFun <| h ·) U i).trans (by rw [e]; rfl)
  choose y k using fun U i => Submodule.mkQ_surjective _ ((Φ.value 𝒢 _ (N U)).1 i)
  exact ⟨y, fun U => ⟨N U, (funext (k U)).symm⟩, fun i => funext fun U => sub_eq_zero.1 <| free U i _ <| (Submodule.Quotient.eq _).1 <|
    (key (k · · |>.symm) U i).symm.trans (by rw [w]; exact congrFun (h U) i)⟩

end Arakelov.Theta.Core
