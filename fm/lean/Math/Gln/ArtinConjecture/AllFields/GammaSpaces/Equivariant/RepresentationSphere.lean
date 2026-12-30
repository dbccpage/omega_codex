import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.RotatingSphere
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Lim

theorem nonempty_rho (G : Type) [Group G] [Finite G] [IsCyclic G] : Nonempty (Rho G 2) := SphereStraightening.nonempty_rho G

variable {p N M : ℕ} {G Γ κ I J : Type} [Group G] [Group Γ] [Field κ] [SmallCategory I] [SmallCategory J] (ρ : Rho G N) (q : I ⥤ SingleObj G)

attribute [local irreducible] H IsTateEquivalence diagramTwistedChains

theorem Rho.sh (p : ℕ) : IsHomologyShift p N (CategoryTheory.Prod.fst _ _) ρ.E :=
  ⟨fun i hi x => ((ρ.shifted _).1 i hi).obj x, fun R _ _ i _ e => e ▸ ((ρ.shifted R).2 i).map Iso.symm⟩

theorem Rho.sh_tw (p : ℕ) (X : I ⥤ GSp) : IsHomologyShift p N X ((tw ρ.E q).obj X) := (ρ.sh p).res (X.prod' q)

theorem Rho.mover (p : ℕ) : Mover p N (und ρ.E) :=
  ⟨(ρ.sh p).res (Prod.sectL GSp (SingleObj.star G)), fun f _ => (ρ.equivalence_map p (Functor.whiskerRight f (Prod.sectL GSp (SingleObj.star G)))).2⟩

theorem Rho.isMod {X : KSp κ I} (h : IsMod p X) : IsMod p ((twistAlong ρ.E q).obj X) := (ρ.sh_tw _ p X).isMod_iff.1 h

theorem Rho.tateEqv_map (u : J ⥤ I) {X Y : KSp κ I} (f : X ⟶ Y) : TateEqv p u ((twistAlong ρ.E q).map f) ↔ TateEqv p u f := by
  rw [tateEqv_def, tateEqv_def]
  exact ρ.equivalence_map p (NatTrans.prod' (Functor.whiskerLeft (u ⋙ Prod.sectL I (SingleObj.star κˣ)) f) (𝟙 (u ⋙ q)))

theorem Rho.linked {α : Type} {u : α → J ⥤ I} {X Y : KSp κ I} (h : Linked p u X Y) :
    Linked p u ((twistAlong ρ.E q).obj X) ((twistAlong ρ.E q).obj Y) :=
  link_map _ (fun _ => ρ.isMod q) (fun _ _ f _ _ h a => (ρ.tateEqv_map q _ f).2 (h a)) h

theorem Rho.tateEqv_euler [Fact p.Prime] (u : SingleObj Γ ⥤ I) (hu : (u ⋙ q).Faithful) {X : KSp κ I} (h : IsMod p X) :
    TateEqv p u (ρ.euler q X) :=
  (tateEqv_def _ _).2 (ρ.equivalence_unit₂ p ((u ⋙ Prod.sectL I (SingleObj.star κˣ) ⋙ X).prod' (u ⋙ q)) hu (h.bounded.imp fun _ h n hn => h n hn _))

variable (G) in
def Rho.id : Rho G 0 where
  E := CategoryTheory.Prod.fst _ _
  η := 𝟙 _
  shifted _ _ := ⟨nofun, fun _ => ⟨.refl _⟩⟩
  hmg _ _ _ _ := ⟨nofun, fun _ => ⟨.refl _⟩⟩
  equivalence_map _ _ _ _ _ _ := .rfl
  equivalence_unit₂ _ _ _ _ _ _ _ := IsTateEquivalence.of_isIso _

def Rho.comp (σ : Rho G M) : Rho G (N + M) where
  E := ρ.E.prod' (CategoryTheory.Prod.snd _ _) ⋙ σ.E
  η := ρ.η ≫ (ρ.E.prod' (CategoryTheory.Prod.snd _ _)).whiskerLeft σ.η
  shifted R _ := (ρ.shifted R).trans ⟨fun i hi => Functor.isZero _ fun _ => ((σ.shifted R).1 i hi).obj _,
    fun i => ⟨((ρ.E.prod' (CategoryTheory.Prod.snd _ _)).isoWhiskerLeft ((σ.shifted R).2 i).some :)⟩⟩
  hmg q X _ χ := (ρ.hmg q X χ).trans (σ.hmg q ((twistAlong ρ.E q).obj X) χ)
  equivalence_map p _ _ _ _ f := (σ.equivalence_map p (Functor.whiskerRight f (ρ.E.prod' (CategoryTheory.Prod.snd _ _)))).trans (ρ.equivalence_map p f)
  equivalence_unit₂ p _ _ _ X h b := (ρ.equivalence_unit₂ p X h b).comp_iff_right.2 <| σ.equivalence_unit₂ p (X ⋙ ρ.E.prod' (CategoryTheory.Prod.snd _ _)) h <|
    b.elim fun d hd => ⟨d + N, fun n hn => ((ρ.sh p).isZero_iff (n - N) n (by omega) (X.obj _)).1 (hd _ (by omega))⟩

theorem nonempty_rho_mul (G : Type) [Group G] [Finite G] [IsCyclic G] : ∀ b, Nonempty (Rho G (2 * b))
  | 0 => ⟨.id G⟩
  | b + 1 => ⟨(nonempty_rho_mul G b).some.comp (nonempty_rho G).some⟩

theorem Mid.faithful_cyc (S : Type) {a b : ℕ} (h : a ∣ b) : (cyc (Mid.c S h) ⋙ SemidirectProduct.rightHom.toFunctor).Faithful := by
  have k (x : Subgroup.zpowers (Mid.c S h)) : x.1.left = 1 := by
    obtain ⟨n, e⟩ := Subgroup.mem_zpowers_iff.1 x.2
    rw [← e, Mid.c, ← map_zpow]; rfl
  exact ⟨fun {_ _} x y e => Subtype.ext (SemidirectProduct.ext ((k x).trans (k y).symm) e)⟩

end ArtinAllFields.GammaSpaceModel
