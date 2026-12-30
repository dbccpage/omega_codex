import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Sylvester
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.HallEmbedding
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology Hall
open Words (System typeOf Copies)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [SemiLength D] [Category E] [Abelian E] {G Λ ι κ : Type} [Ring Λ] [Fintype ι] [Fintype κ]
  {X Y : C} {c : C → ℝ}

theorem rank_map_mat (F : C ⥤ D) [F.Additive] (ρ : Λ →+* End X) (b : Matrix κ ι Λ) : rank (mat (mapAction ρ F) b) = rank (F.map (mat ρ b)) := by
  classical
  let q (ι : Type) [Fintype ι] : Copies ι (F.obj X) _ := ⟨(F.map <| biproduct.ι (fun _ : ι => X) ·), (F.map <| biproduct.π (fun _ => X) ·), fun _ _ => by
    rw [← F.map_comp, biproduct.ι_π]; split_ifs <;> simp⟩
  simp only [(q ι).rank_mat (q κ), q, act_mapAction, ← F.map_comp, ← F.map_sum]
  congr 2; ext
  simp [mat, Preadditive.sum_comp, Preadditive.comp_sum, biproduct.ι_π, biproduct.ι_π_assoc, ite_comp, comp_ite]

abbrev poly (ω : G → (X ⟶ X)) : FreeRing G →+* End X := FreeRing.lift (R := End X) ω

@[simp] theorem poly_of (ω : G → (X ⟶ X)) (g) : act (poly ω) (.of g) = ω g := FreeRing.lift_of (R := End X) ω g

theorem poly_map (F : C ⥤ E) [F.Additive] (ω : G → (X ⟶ X)) : poly (F.map <| ω ·) = mapAction (poly ω) F :=
  FreeRing.hom_ext fun g => (poly_of ..).trans (congrArg F.map (poly_of ω g).symm)

def typeBy (ρ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → ℝ) (ω : G → (X ⟶ X)) (p : System G) : ℝ :=
  ρ (mat (poly ω) (.of fun (j : Option p.κ) i => j.elim (p.a i) (p.b · i))) - ρ (mat (poly ω) (.of p.b))

theorem typeOf_comap (F : C ⥤ D) [F.Additive] (ω : G → (X ⟶ X)) : typeOf (X := F.obj X) (F.map <| ω ·) = typeBy (fun _ _ f => rank (F.map f)) ω := funext fun p => by
  simp only [typeBy, ← rank_map_mat, ← poly_map]; exact rank_solved ..

theorem typeOf_eq {X : D} (ω : G → (X ⟶ X)) : typeOf ω = typeBy (fun _ _ f => rank f) ω := typeOf_comap (𝟭 _) ω

@[simp] theorem typeOf_image {X : D} (ω : G → (X ⟶ X)) (y) : typeOf ω (.image y) = rank (act (poly ω) y) := by
  have := kernel.ι_of_zero (biproduct.hom_ext (mat (poly ω) (.of (System.image y).b)) 0 nofun)
  exact (rank_epi_comp ..).trans (.trans (congrArg rank (by ext; simp)) (rank_epi_comp (biproduct.π (fun _ : Unit => X) ()) _))

theorem typeOf_one {X : D} (ω : G → (X ⟶ X)) : typeOf ω (.image 1) = len X := by simp

theorem poly_comm {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} {f} (h : ∀ g, a g ≫ f = f ≫ b g) (y) : act (poly a) y ≫ f = f ≫ act (poly b) y := by
  induction y with
  | mul _ _ x y => rw [← act_comp, ← act_comp, Category.assoc, x, reassoc_of% y]
  | _ => simp [*]

theorem mat_comm {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} {f} (h : ∀ g, a g ≫ f = f ≫ b g) (m : Matrix κ ι _) :
    mat (poly a) m ≫ biproduct.map (fun _ => f) = biproduct.map (fun _ => f) ≫ mat (poly b) m := by ext; simp [mat, poly_comm h]

theorem typeOf_congr {X Y : D} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (e : X ≅ Y) (h : ∀ g, a g ≫ e.hom = e.hom ≫ b g) : typeOf a = typeOf b := by
  have k {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι _) := congrArg rank (mat_comm h m)
  simp only [rank_comp_mono, rank_epi_comp] at k
  ext; simp only [typeOf_eq, typeBy, k]

theorem typeOf_biprod {X Y : D} (a : G → (X ⟶ X)) (b : G → (Y ⟶ Y)) : typeOf (X := X ⊞ Y) (fun g => biprod.map (a g) (b g)) = typeOf a + typeOf b := by
  let Z : Bool → D := (cond · X Y)
  let ω (g) : Z ⟶ Z := Bool.rec (b g) (a g)
  have e := typeOf_comap (Glue.sum (Pi.eval (fun _ => D) true) (Pi.eval _ false)) ω
  refine e.trans (.trans ?_ (congrArg₂ _ (typeOf_comap (Pi.eval _ true) ω) (typeOf_comap (Pi.eval _ false) ω)).symm)
  ext; simp only [typeBy, rank_biprod_map, Pi.add_apply]; ring

theorem rank_mat_of_type [SemiLength C] {Z : D} {a : G → (X ⟶ X)} {b : G → (Z ⟶ Z)} {r s : ℝ} (h : r • typeOf a = s • typeOf b) (m : Matrix κ ι _) :
    r * rank (mat (poly a) m) = s * rank (mat (poly b) m) := by
  revert m
  refine Fintype.induction_empty_option (P := fun κ _ => ∀ m : Matrix κ ι _, r * rank (mat (poly a) m) = s * rank (mat (poly b) m))
    (fun α β _ e ih m => ?_) (fun m => ?_) (fun α _ ih m => ?_) κ
  · let _ := Fintype.ofEquiv β e.symm
    convert ih (m.submatrix e id) using 2 <;>
      exact (rank_comp_mono _ (biproduct.whiskerEquiv (g := fun _ : α => _) e.symm fun _ => .refl _).hom).symm.trans
        (congrArg rank (by ext; simp [mat, biproduct.whiskerEquiv_hom_eq_lift, -biproduct.whiskerEquiv_hom]))
  · rw [biproduct.hom_ext (mat (poly a) m) 0 nofun, biproduct.hom_ext (mat (poly b) m) 0 nofun]; simp
  · have e := congrFun h ⟨m none, (m <| some ·)⟩
    have k : (.of fun (j : Option α) i => j.elim (m none i) fun x => m (some x) i) = m := by ext (_ | _) <;> rfl
    simp only [typeOf_eq, typeBy, Pi.smul_apply, smul_eq_mul, k] at e
    linarith [ih (.of (m <| some ·))]

variable (c) in
def lifted (ω : G → (X ⟶ X)) : System G → ℝ := typeBy (fun _ Y f => c Y - c (cokernel f)) ω

theorem typeOf_lifts {H : C ⥤ D} (l : Lifts H c) (ω : G → (X ⟶ X)) : typeOf (X := H.obj X) (H.map <| ω ·) = lifted c ω := by
  have := l.1; simp only [typeOf_comap, l.rank, lifted]

theorem lifted_smul (r : ℝ) (ω : G → (X ⟶ X)) : lifted (r * c ·) ω = r • lifted c ω := by ext; simp [lifted, typeBy, mul_sub]

theorem tendsto_lifted {I : Type*} {l : Filter I} {d : I → C → ℝ} (t : ∀ X, Tendsto (d · X) l (𝓝 (c X))) (ω : G → (X ⟶ X)) (p) :
    Tendsto (fun i => lifted (d i) ω p) l (𝓝 (lifted c ω p)) := ((t _).sub (t _)).sub ((t _).sub (t _))

theorem isSylvester_limit {I : Type*} {l : Filter I} [l.NeBot] {d : I → C → ℝ} (t : ∀ X, Tendsto (d · X) l (𝓝 (c X))) (h : ∀ i, IsSylvester (d i)) : IsSylvester c :=
  ⟨fun f e => le_of_tendsto_of_tendsto' (t _) (t _) fun i => (h i).mono f e, fun z => tendsto_nhds_unique (t _) (by simp [(h _).zero z]),
    fun f g => le_of_tendsto_of_tendsto' ((t _).add (t _)) ((t _).add (t _)) fun i => (h i).comp f g⟩

variable [Linear ℚ C] (h : IsSylvester c)
include h

theorem lifted_comap (F : E ⥤ C) [F.Additive] [PreservesFiniteColimits F] {X} (ω : G → (X ⟶ X)) : lifted (c <| F.obj ·) ω = lifted c (F.map <| ω ·) :=
  let ⟨_, _, l⟩ := h.exists_lift; (typeOf_lifts (h.lifts_comp l F) ω).symm.trans (typeOf_lifts l _)

theorem lifted_congr {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (e : X ≅ Y) (k : ∀ g, a g ≫ e.hom = e.hom ≫ b g) : lifted c a = lifted c b := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  simpa only [typeOf_lifts l] using typeOf_congr (a := (H.map <| a ·)) (b := (H.map <| b ·)) (H.mapIso e) fun g => by simpa using H.congr_map (k g)

theorem lifted_one (ω : G → (X ⟶ X)) : lifted c ω (.image 1) = c X := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  rw [← typeOf_lifts l, typeOf_one, l.len]

theorem sylvester_power (X : C) : c (⨁ fun _ : ι => X) = Fintype.card ι * c X := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  have := l.1
  simp [← l.len, len_congr (H.mapBiproduct fun _ : ι => X)]

theorem lifted_le {d : C → ℝ} (k : IsSylvester d) (le : ∀ {X Y} (f : X ⟶ Y), c Y - c (cokernel f) ≤ d Y - d (cokernel f)) (ω : G → (X ⟶ X)) (p) :
    c X - lifted c ω p ≤ d X - lifted d ω p := by
  let m := mat (poly ω) (.of fun (j : Option p.κ) i => j.elim (p.a i) (p.b · i))
  let π := biproduct.lift fun j : p.κ => biproduct.π (fun _ => X) (some j)
  have : Epi π := epi_of_epi_fac (f := biproduct.lift fun j : Option p.κ => j.elim 0 (biproduct.π fun _ => X)) (h := 𝟙 _) (biproduct.hom_ext _ _ (by simp [π]))
  let q := cokernel.map m (mat (poly ω) (.of p.b)) (𝟙 _) π (by ext; simp [m, π, mat])
  have : Epi q := epi_of_epi_fac (cokernel.π_desc ..)
  have e := le (kernel.ι q)
  rw [h.coker (shortExact_kernel q).gIsCokernel, k.coker (shortExact_kernel q).gIsCokernel] at e
  simp only [lifted, typeBy, sylvester_power h, sylvester_power k, Fintype.card_option, Nat.cast_succ]
  dsimp [m] at e; linarith

end FormsAsCovers.Summit.Far.Lift.Worlds
