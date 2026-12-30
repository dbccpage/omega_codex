import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCochains
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {R Γ Γ' V W : Type} [CommRing R] [Group Γ] [Group Γ']
open ArtinSoluble.Z.K hiding ExactAt cob

variable (p) in
structure _root_.ArtinAllFields.Ch.Sys.HasMeans {A : Type} [AddCommGroup A] [Module R A] [Mean p A] (Φ : Sys R Γ V A) : Prop extends Φ.Valid where
  isMean : ∀ γ, IsMean p (Φ.ρ γ)
  pair : ∀ s, s ≠ [] → MeanPair p (Φ.sub s : Set A) (Φ.null s)

instance (priority := 50) chains_module_zmod {A : Type} [AddCommGroup A] [Module R A] [Algebra (ZMod p) R] (Φ : Sys R Γ V A) : Module (ZMod p) Φ.Ch :=
  .compHom _ (algebraMap (ZMod p) R)

variable (J Γ) in
structure GAct where
  q : ∀ {i j : J}, (i ⟶ j) → Γ →* Γ
  q_id : ∀ j γ, q (𝟙 j) γ = γ
  q_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) γ, q (φ ≫ ψ) γ = q ψ (q φ γ)

namespace GAct

structure Tot (Q : GAct J Γ) where
  j : J

variable (Q : GAct J Γ)

@[simps id comp] instance cat : SmallCategory Q.Tot where
  Hom x y := Γ × (x.j ⟶ y.j)
  id _ := (1, 𝟙 _)
  comp a b := (b.1 * Q.q b.2 a.1, a.2 ≫ b.2)
  id_comp := by simp
  comp_id := by simp [q_id]
  assoc := by simp [q_comp, mul_assoc]

abbrev base : Q.Tot ⥤ J where
  obj := Tot.j
  map := Prod.snd

def ι (x : Q.Tot) : Γ →* CategoryTheory.End x := ⟨⟨fun γ => (γ, 𝟙 _), rfl⟩, fun a b => show _ = (a * Q.q (𝟙 x.j) b, 𝟙 x.j ≫ 𝟙 x.j) by simp [q_id]⟩

theorem isQuot : IsQuot Q.base Q.ι := by
  refine ⟨fun j => ⟨⟨j⟩, rfl⟩, ⟨fun φ => ⟨(1, φ), rfl⟩⟩, fun _ _ => rfl, ?_⟩
  rintro i j ⟨a, φ⟩ ⟨b, _⟩ ⟨⟩
  exact ⟨b * a⁻¹, by simp [ι, q_id], fun γ h => eq_mul_inv_of_mul_eq (by simpa [ι, q_id] using congrArg Prod.fst h)⟩

abbrev totMap (P : GAct I Γ') (Q : GAct J Γ) (u : I ⥤ J) (r : Γ' →* Γ) (h : ∀ {i j} (φ : i ⟶ j) γ, r (P.q φ γ) = Q.q (u.map φ) (r γ)) : P.Tot ⥤ Q.Tot where
  obj x := ⟨u.obj x.j⟩
  map a := (r a.1, u.map a.2)
  map_id := by simp
  map_comp := by simp [h]

abbrev toGrp {G : Type} [Group G] (θ : Γ →* G) (w : J ⥤ SingleObj G) (h : ∀ {i j} (φ : i ⟶ j) γ, SemiconjBy (M := G) (w.map φ) (θ γ) (θ (Q.q φ γ))) :
    Q.Tot ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map a := HMul.hMul (β := G) (θ a.1) (w.map a.2)
  map_id x := (congrArg₂ (fun a b : G => a * b) θ.map_one (w.map_id x.j)).trans (one_mul _)
  map_comp a b := by
    simp only [cat_comp, map_mul, Functor.map_comp, SingleObj.comp_as_mul, mul_assoc]
    rw [← mul_assoc (θ (Q.q _ _)), ← h, mul_assoc]

end GAct

variable {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module R (A j)]

variable (p) in
structure SystemDiagram (Φ : ∀ j, Sys R Γ V (A j)) extends GAct J Γ, Act J V, MeanDiagram p A where
  valid : ∀ j, (Φ j).HasMeans p
  isMap : ∀ {i j} (φ : i ⟶ j), (Φ i).IsMap (Φ j) (q φ) (act φ) (map φ)
  eqv : ∀ {i j} (φ : i ⟶ j) γ a, map φ ((Φ i).ρ γ a) = (Φ j).ρ (q φ γ) (map φ a)

theorem IsMap.of_surjective {u : I ⥤ J} {v : J ⥤ K} {X : Cx p I} {Y : Cx p J} {Z : Cx p K} {e f} {g : ∀ j, Y.M j → Z.M (v.obj j)} (h : IsMap u X Y 0 f)
    (o : Surjective u.obj) (fu : u.Full) (su : ∀ i, Surjective (f i)) (k : IsMap (u ⋙ v) X Z e fun i x => g _ (f i x)) : IsMap v Y Z e g := by
  refine ⟨⟨o.forall.2 fun i => (su i).forall₂.2 fun x y => by rw [← h.add]; exact k.add i x y, o.forall.2 fun i n => (su i).forall.2 fun x m => ?_, ?_⟩,
    o.forall.2 fun i => (su i).forall.2 fun x => by rw [h.comm]; exact k.comm i x⟩
  · have := (h.isHom i).deg.map_part (X.isDG i) (Y.isDG _) n x
    rw [add_zero, h.lm_apply _ x, (Y.isDG _).part_self m] at this
    exact this ▸ k.deg i ((X.isDG i).part_mem n x)
  · intro i j φ
    obtain ⟨i, rfl⟩ := o i
    obtain ⟨j, rfl⟩ := o j
    obtain ⟨φ, rfl⟩ := u.map_surjective φ
    exact (su i).forall.2 fun x => by rw [← h.nat]; exact k.nat φ x

namespace SystemDiagram
variable {Φ : ∀ j, Sys R Γ V (A j)} (D : SystemDiagram p Φ)

@[simps -fullyApplied act map sub null] def cover : Fam p V fun x : D.Tot => A x.j where
  act {_ y} a x := (Φ y.j).act a.1 (D.act a.2 x)
  act_id x := by simp [D.act_id, (D.valid _).act_one]
  act_comp a b := by simp [D.act_comp, (D.valid _).act_mul, (D.isMap _).act]
  map {_ y} a := .mk' (fun x => (Φ y.j).ρ a.1 (D.map a.2 x)) (by simp [((D.valid _).lin _).1])
  map_id x := by simp [D.map_id, (D.valid _).ρ_one]
  map_comp a b := by simp [D.map_comp, (D.valid _).ρ_mul, D.eqv]
  isMean a := ((D.valid _).isMean _).comp (D.isMean _)
  sub x s := ((Φ x.j).sub s).toAddSubgroup
  null x s := ((Φ x.j).null s).toAddSubgroup
  sub_anti x := (D.valid _).sub_anti
  null_anti x := (D.valid _).null_anti
  sub_act a s n x m := by simpa [comp_def] using (D.valid _).sub_act a.1 _ _ ((D.isMap a.2).sub s n x m)
  null_act a s n x m z := by simpa [comp_def] using (D.valid _).null_act a.1 _ _ ((D.isMap a.2).null s n x m z)
  pair x := (D.valid _).pair

variable [∀ j, Module (ZMod p) (Φ j).Ch]

abbrev cx : Cx p J where
  M j := (Φ j).Ch
  isDG j := { (D.valid j).isDifferentialGraded₂ with d_smul := ZMod.map_smul d, smul_mem := fun r _ _ m => ZMod.smul_mem m r }
  map {i j} φ := ((Φ i).map (Φ j) (D.act φ) (D.map φ)).toAddMonoidHom
  isHom φ := (D.isMap φ).isHom (D.valid _).1 (D.valid _).1
  map_id j := Sys.Ch.ind (fun s a m => by simp [(D.isMap _).map_of m, D.map_id]) (by simp +contextual)
  map_comp φ ψ := Sys.Ch.ind' (by simp) (fun s n a m => by
    simp only [LinearMap.toAddMonoidHom_coe, (D.isMap _).map_of m, (D.isMap _).map_of ((D.isMap φ).sub s n a m), D.map_comp, D.list_comp]) (by simp +contextual)

variable [Fact p.Prime] [∀ j, Module (ZMod p) (A j)]

theorem mapCo : D.cover.MapCo D.base D.cx 0 fun x => (Φ x.j).of :=
  ⟨⟨fun x => ⟨by simp, fun s _ => ((Φ _).isCo_of.lin s).add, fun _ _ _ _ => Sys.of_null⟩, fun _ _ _ _ _ => Sys.of_mem (by simp), fun φ s n a m => by
    simpa [comp_def, (D.isMap _).map_of m] using (D.valid _).of_act φ.1 ((D.isMap φ.2).sub s n a m)⟩, fun _ _ _ _ => (D.valid _).d_of⟩

def proj (x : D.Tot) : D.cover.FamilyChains x →ₗ[ZMod p] (Φ x.j).Ch := (D.cover.sys x).desc (Φ x.j).of

theorem proj_of {x : D.Tot} {s a} (m : a ∈ (Φ x.j).sub s) : D.proj x (D.cover.of x s a) = (Φ x.j).of s a := (D.mapCo.co x).desc_of m

theorem proj_surjective (x) : Surjective (D.proj x) := Sys.Ch.ind (fun _ _ m => ⟨_, D.proj_of m⟩) fun _ _ => (LinearMap.range (D.proj x)).add_mem

theorem isKan : IsKan D.base D.cover.cx D.cx fun x => D.proj x :=
  D.cover.isKan_orbits D.isQuot (Φ := fun x => Φ x.j)
    (fun x => ⟨(D.valid _).1, by simp [GAct.ι, D.act_id], by simp [GAct.ι, D.map_id], fun _ _ => .rfl, fun _ _ => .rfl⟩) (fun _ => .refl _) D.mapCo.isMap
    fun _ _ _ _ => D.proj_of

variable [StableData p] [Stable p] (L : OrientedSphereDiagram p D.Tot)

def lift : Lift D.cx := D.isKan.lift (L • D.cover.lift)

theorem proj_sph : Sph D.base (L • D.cover.lift) (D.lift L) 0 fun x => D.proj x := D.isKan.sph_lift _

theorem sphCo : D.cover.SphCo L D.base (D.lift L) 0 fun x => (Φ x.j).of := ⟨by simp, _, D.proj_sph L, fun _ _ _ _ => D.proj_of⟩

theorem lift_mul (M : OrientedSphereDiagram p J) : D.lift (OrientedSphereDiagram.comap D.base M * L) = M • D.lift L := D.isKan.lift_eq (by rw [mul_smul]; exact (D.proj_sph L).twist M)

variable {L} in
theorem sph_of_co {v : J ⥤ K} {Z : Cx p K} {c : Lift Z} {e η} (h : D.cover.SphCo L (D.base ⋙ v) c e η) (g : ∀ j, (Φ j).Ch → Z.M (v.obj j))
    (add : ∀ j x y, g j (x + y) = g j x + g j y) (k : ∀ j s, s ≠ [] → ∀ a ∈ (Φ j).sub s, g j ((Φ j).of s a) = η ⟨j⟩ s a) : Sph v (D.lift L) c e g :=
  have s := h.sph (fun x z => g x.j (D.proj x z)) (fun _ _ _ => by rw [map_add, add]) fun x s n a m => by rw [D.proj_of m, k _ s n a m]
  D.isKan.sph (D.proj_sph L) (D.mapCo.isMap.of_surjective D.isQuot.obj D.isQuot.full D.proj_surjective s.isMap) s

theorem sph_map {B : I → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, Module R (B j)] [∀ j, Module (ZMod p) (B j)] {Ψ : ∀ i, Sys R Γ' W (B i)}
    [∀ i, Module (ZMod p) (Ψ i).Ch] (E : SystemDiagram p Ψ) (u : I ⥤ J) {r : Γ' →* Γ} {π : W → V} {f : ∀ i, B i → A (u.obj i)}
    (h : ∀ i, (Ψ i).IsMap (Φ (u.obj i)) r π (f i)) (hr : ∀ {i j} (φ : i ⟶ j) γ, r (E.q φ γ) = D.q (u.map φ) (r γ))
    (act : ∀ {i j} (φ : i ⟶ j) x, π (E.act φ x) = D.act (u.map φ) (π x))
    (nat : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ (Ψ i).sub s, f j (E.map φ a) = D.map (u.map φ) (f i a))
    (me : ∀ i s, s ≠ [] → ∀ v : Fin p → B i, (∀ k, v k ∈ (Ψ i).sub s) → f i (mean v) - mean (fun k => f i (v k)) ∈ (Φ _).null (s.map π)) :
    Sph u (E.lift (OrientedSphereDiagram.comap (E.totMap D.toGAct u r hr) L)) (D.lift L) 0 fun i => (Ψ i).map (Φ _) π (f i) :=
  have k : E.cover.Hom D.cover (E.totMap D.toGAct u r hr) π fun x _ => f x.j :=
    ⟨by simp [(h _).act, act], fun _ => (h _).sub, fun _ => (h _).null, fun x s n a ha b hb => by simp [((h _).lin s n).add a ha b hb], by simp,
      fun φ s n a m => by simp [(h _).eqv _ _ (by simpa) _ ((E.isMap φ.2).sub s n a m), nat φ.2 s n a m], fun _ => me _⟩
  E.sph_of_co ((D.sphCo L).pull k) _ (by simp) fun _ _ _ _ => (h _).map_of

end SystemDiagram
end ArtinAllFields.SphereSpectrum
