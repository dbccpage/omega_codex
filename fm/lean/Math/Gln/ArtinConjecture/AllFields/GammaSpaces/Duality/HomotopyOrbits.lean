import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.SmashProduct
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.InducedCells
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A G Γ : Type} [CommGroup A] [Group G] [Group Γ] (R : Action SimplicialGammaGroup A) (Q : Fib) {X X' X'' Y Y' Y'' : Space A}

section
variable (f : X' ⟶ X) (g : Y ⟶ Y') (f' : X'' ⟶ X') (g' : Y' ⟶ Y'')

def targetSmashMap : TT X Y R ⟶ TT X' Y' R := (smashMap g (un.map (res R f))).hom
def mmap : MM X Y R Q ⟶ MM X' Y' R Q := (un.map (res _ f)).hom ≫ (un.map (mapsMap (Q.on.map (smashMap g (𝟙 _))))).hom

@[simp] lemma res_id {n K} (φ : GammaElement _ n K) : ap (un.map (res R (𝟙 X))).hom φ = φ := val_ext fun _ _ _ => val_res ..

@[simp] lemma tmap_id_id : targetSmashMap R (𝟙 X) (𝟙 Y) = 𝟙 _ := smash_ext fun _ _ y φ => congrArg (pair y) (res_id R φ)
@[simp] lemma mmap_id : mmap R Q (𝟙 X) (𝟙 Y) = 𝟙 _ := ap_ext fun _ _ φ => val_ext (by simp [mmap])

@[reassoc (attr := simp)] lemma targetSmashMap_comp : targetSmashMap R f g ≫ targetSmashMap R f' g' = targetSmashMap R (f' ≫ f) (g ≫ g') :=
  smash_ext fun n _ y φ => congrArg (pair ((g ≫ g').hom.app n y)) (val_ext fun _ _ _ => by simp)

@[simp] lemma mmap_comp : mmap R Q f g ≫ mmap R Q f' g' = mmap R Q (f' ≫ f) (g ≫ g') := by
  have := smashMap_comp g g' (𝟙 (un.obj R)) (𝟙 _)
  rw [Category.id_comp] at this
  exact ap_ext fun _ _ φ => val_ext (by simp [mmap, ← this])

lemma tmap_comp_mu : targetSmashMap R f g ≫ mu X' Y' R Q = mu X Y R Q ≫ mmap R Q f g := smash_ext fun _ _ y φ => val_ext (by simp [targetSmashMap, mmap])

lemma unit_mmap : unit X' R Q ≫ mmap R Q (𝟙 _) f = unit X R Q ≫ mmap R Q f (𝟙 _) := ap_ext fun _ _ r => val_ext (by simp [mmap])

lemma tmap_comp_eval {F F'} (h : f ≫ F = F' ≫ f) : targetSmashMap R (𝟙 _) f ≫ eval R F = targetSmashMap R f (𝟙 _) ≫ eval R F' :=
  smash_ext fun n _ y φ => congrArg (fun u : X' ⟶ X => val φ (𝟙 _ ≫ 𝟙 _) (u.hom.app n y)) h

variable (ρ : G →* Aut X) (σ : G →* Aut Y)

attribute [irreducible] mmap

def conjAct {V : GSp} (t : (X ⟶ X) → (Y ⟶ Y) → (V ⟶ V)) (h : t (𝟙 _) (𝟙 _) = 𝟙 _) (h' : ∀ f g f' g', t f g ≫ t f' g' = t (f' ≫ f) (g ≫ g')) :
    Action GSp G :=
  ⟨V, ⟨fun a => t (ρ a).inv (σ a).hom, by rw [map_one, map_one]; exact h⟩, fun a b => by dsimp only; rw [map_mul, map_mul]; exact (h' ..).symm⟩

def TA : Action GSp G := conjAct ρ σ (targetSmashMap R) (tmap_id_id R) (targetSmashMap_comp R)
def MappingConjugationAction : Action GSp G := conjAct ρ σ (mmap R Q) (mmap_id R Q) (mmap_comp R Q)

def muA : TA R ρ σ ⟶ MappingConjugationAction R Q ρ σ := ⟨mu X Y R Q, fun _ => tmap_comp_mu R Q _ _⟩

def IsEquivariantMap (f : X ⟶ Y) : Prop := ∀ a, (ρ a).hom ≫ f = f ≫ (σ a).hom

lemma isEquivariantMap_id : IsEquivariantMap ρ ρ (𝟙 _) := fun _ => rfl

def borelUnit : cst.obj (B G) ⊗ (un.obj R).V ⟶ borel₂ (MappingConjugationAction R Q ρ ρ) := borelIn (MappingConjugationAction R Q ρ ρ) (unit X R Q) fun a =>
  (fun e : X ≅ X => show unit X R Q ≫ mmap R Q e.inv e.hom = unit X R Q by simpa using unit_mmap R Q e.hom =≫ mmap R Q e.inv (𝟙 _)) (ρ a)

variable {ρ σ f g} {ρ' : G →* Aut X'} {σ' : G →* Aut Y'}

lemma eval_inv {F : X ⟶ X} (h : IsEquivariantMap ρ ρ F) (a : G) : targetSmashMap R (ρ a).inv (ρ a).hom ≫ eval R F = eval R F :=
  (fun (e : X ≅ X) (h : e.hom ≫ F = F ≫ e.hom) => show targetSmashMap R e.inv e.hom ≫ eval R F = eval R F by
    simpa using targetSmashMap R e.inv (𝟙 _) ≫= tmap_comp_eval R e.hom h) (ρ a) (h a)

def borelEval {F : X ⟶ X} (h : IsEquivariantMap ρ ρ F) : borel₂ (TA R ρ ρ) ⟶ cst.obj (B G) ⊗ (un.obj R).V := borelOut (TA R ρ ρ) (eval R F) (eval_inv R h)

lemma IsEquivariantMap.inv (h : IsEquivariantMap ρ' ρ f) (a : G) : f ≫ (ρ a).inv = (ρ' a).inv ≫ f := by
  have := h a⁻¹
  rw [map_inv, map_inv] at this
  exact this.symm

def tA (hf : IsEquivariantMap ρ' ρ f) (hg : IsEquivariantMap σ σ' g) : TA R ρ σ ⟶ TA R ρ' σ' :=
  ⟨targetSmashMap R f g, fun a => (targetSmashMap_comp R (ρ a).inv (σ a).hom f g).trans (by rw [hf.inv, hg]; exact (targetSmashMap_comp ..).symm)⟩

def mA (hf : IsEquivariantMap ρ' ρ f) (hg : IsEquivariantMap σ σ' g) : MappingConjugationAction R Q ρ σ ⟶ MappingConjugationAction R Q ρ' σ' :=
  ⟨mmap R Q f g, fun a => (mmap_comp R Q (ρ a).inv (σ a).hom f g).trans (by rw [hf.inv, hg]; exact (mmap_comp ..).symm)⟩

lemma borelMap_tA_comp_borelMap_muA (hf : IsEquivariantMap ρ' ρ f) (hg : IsEquivariantMap σ σ' g) : borelMap (tA R hf hg) ≫ borelMap (muA R Q ρ' σ') = borelMap (muA R Q ρ σ) ≫ borelMap (mA R Q hf hg) :=
  ap_ext fun _ _ x => Prod.ext rfl (ap_congr (tmap_comp_mu R Q f g) x.2)
end

variable {p n d : ℕ} [Fact p.Prime] (ρ : Cyc p n →* Aut X)

lemma isEquivariantMap_fixedInclusion : IsEquivariantMap 1 ρ (fixι (ρ (.ofAdd 1))) := fun a => hom_ext' fun m x => by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Multiplicative.ofAdd 1 ^ k = a := ⟨a.toAdd.val, by simp [← ofAdd_nsmul]⟩
  exact Eq.symm (((MulAction.stabilizer (Aut X) x.1).comap ρ).pow_mem (x := .ofAdd 1) x.2 k)

lemma layered_fix (hA : ∀ a : A, a ^ p ^ (n + 1) = 1 → a = 1) (hX : X.V.HasDimensionLT d) (σ : Cyc p n →* Aut Y) :
    Nonempty (Layered (powMonoidHom (p ^ n)) (tA R (isEquivariantMap_id σ) (isEquivariantMap_fixedInclusion ρ))) := by
  classical
  obtain ⟨c, c1, c2, c3⟩ := exists_col ρ
  let Z {m} (y : X.V.obj m) : Prop := Stuck A y ∨ ρ (.ofAdd 1) • y = y
  have zm {m l} {y : X.V.obj m} (h : Z y) (f : X.V.obj m → X.V.obj l) (h1 : ∀ (a : A) y, f (a • y) = a • f y)
    (h2 : f (ρ (.ofAdd 1) • y) = ρ (.ofAdd 1) • f y) : Z (f y) := h.imp (·.map f h1) fun e => by rw [← h2, e]
  have z1 {m} (a : A) {y : X.V.obj m} (h : Z y) : Z (a • y) := zm h (a • ·) (smul_comm a) (smul_comm _ a y).symm
  have z2 {m} (g) {y : X.V.obj m} (h : Z y) : Z (ρ g • y) := zm h (ρ g • ·) (smul_comm _) (by simp only [smul_smul, ← map_mul, mul_comm])
  have z3 {m l} (θ : m ⟶ l) {y : X.V.obj m} (h : Z y) : Z (X.V.map θ y) := zm h (X.V.map θ ·) (face_smul θ) (face_aut θ _ _)
  let r {m} (y : X.V.obj m) : ℕ := if Z y then 0 else dm X.V y + 1
  have r0 {m} (y : X.V.obj m) : r y = 0 ↔ Z y := by simp [r]
  have r1 {m} (a : A) (y : X.V.obj m) : r (a • y) = r y := if_congr ⟨fun h => by simpa using z1 a⁻¹ h, z1 a⟩ rfl (by rw [simplexDim_smul])
  have r2 {m} (g) (y : X.V.obj m) : r (ρ g • y) = r y := if_congr ⟨fun h => by simpa using z2 g⁻¹ h, z2 g⟩ rfl (by rw [dm_aut_smul])
  have r3 {m} (y : X.V.obj m) : r y ≤ dm X.V y + 1 := by dsimp only [r]; split_ifs <;> omega
  have r4 {m} {y : X.V.obj m} (h : r y ≠ 0) : r y = dm X.V y + 1 := if_neg (mt (r0 y).2 h)
  have r5 {m l} (θ : m ⟶ l) (y : X.V.obj m) : r (X.V.map θ y) ≤ r y := by
    by_cases h : r y = 0
    · rw [(r0 _).2 (z3 θ ((r0 y).1 h)), h]
    · exact r4 h ▸ (r3 _).trans (Nat.succ_le_succ (simplexDim_map_le _ _))
  have key {m} {y : X.V.obj m} (hy : r y ≠ 0) {h} (e : ∃ a : A, ρ h • y = a • y) : h ^ p ^ n = 1 := by
    obtain ⟨a, e⟩ := e
    have card : Nat.card (Cyc p n) = p ^ (n + 1) := Nat.card_zmod _
    have o : h ^ p ^ (n + 1) = 1 := (congrArg (h ^ ·) card).symm.trans pow_card_eq_one'
    have (k : ℕ) : a ^ k • y = ρ (h ^ k) • y := by
      induction' k with k ih
      · simp
      · rw [pow_succ', mul_smul, ih, pow_succ h, map_mul, mul_smul, e, smul_comm _ a]
    obtain rfl := hA a (by_contra fun ne => hy ((r0 y).2 (.inl ⟨_, ne, by simp [this, o]⟩)))
    by_contra ne
    have top : Subgroup.zpowers h = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, card, orderOf_eq_prime_pow ne o])
    exact hy ((r0 y).2 (.inr ((Subgroup.zpowers_le (H := (MulAction.stabilizer (Aut X) y).comap ρ)).2 (e.trans (one_smul _ _))
      (top.ge (Subgroup.mem_top (G := Cyc p n) (.ofAdd 1))))))
  exact ⟨
    { inj := inj_smash (fixι _) (fun _ => Subtype.val_injective) (f := un.map (res R (𝟙 Y))) fun _ _ x y h => by rwa [res_id, res_id] at h
      top := d
      rk := pairLift (fun y _ => r y) (fun a y _ => r1 a y) fun _ _ _ => rfl
      col := pairLift (fun y _ => c _ y) (fun a y _ => c1 _ a y) fun _ _ _ => rfl
      rk_le := by rintro m K ⟨y, φ⟩; exact (r3 y).trans (simplexDim_lt_of_hasDimensionLT hX y)
      rk_ap := by rintro m K ⟨y, φ⟩; exact (r0 y.1).2 (.inr y.2)
      rk_zero := by
        rintro m K ⟨y, φ⟩ h
        exact ((r0 y).1 h).imp (pair_stuck · φ) fun e => ⟨pair (Y := fix _) ⟨y, e⟩ φ, congrArg (pair y) (res_id R φ)⟩
      rk_smul := by rintro m K g ⟨y, φ⟩; exact r2 g y
      rk_gm := by rintro m K L u ⟨y, φ⟩; rfl
      rank_face_le := by rintro m l K θ ⟨y, φ⟩; exact r5 θ y
      col_gm := by rintro m K L u ⟨y, φ⟩; rfl
      colour_face := by
        rintro m l K θ ⟨y, φ⟩ (h : r y ≠ 0) (e : r (X.V.map θ y) = r y)
        exact c2 _ _ θ y (Nat.succ_injective ((r4 (e ▸ h)).symm.trans (e.trans (r4 h))))
      col_smul := by
        rintro m K g ⟨y, φ⟩ h
        exact div_eq_one.1 ((div_pow _ _ _).symm.trans (key (y := y) h (c3 _ g y))) }⟩

lemma map_sq {C : Type*} [Category* C] {Λ : Type} [Ring Λ] (k : C ⥤ ModuleCat.{0} Λ) {a b c d : C} {f : a ⟶ b} {g : b ⟶ d} {u : a ⟶ c} {v : c ⟶ d}
    (w : f ≫ g = u ≫ v) (x) : k.map g (k.map f x) = k.map v (k.map u x) := ConcreteCategory.congr_hom ((CommSq.mk w).map k).w x

theorem trace_fixed (S : StableTheory p) (j : ℤ) {P : Space A} {ι : P ⟶ X} (hι : IsEquivariantMap 1 ρ ι)
    (hl : ∀ (Y : Space A) (σ : Cyc p n →* Aut Y), Nonempty (Layered (powMonoidHom (p ^ n)) (tA R (isEquivariantMap_id σ) hι)))
    {F F'} (hF : IsEquivariantMap ρ ρ F) (w : ι ≫ F = F' ≫ ι) (hμ : IsEqv (ZMod p) (mu P X R Q)) : ∃ d, ∀ v x y,
      (S.H j).map (borelMap (muA R Q ρ ρ)) x = (S.H j).map (borelUnit R Q ρ) v →
      (S.H j).map (cst.obj (B (Cyc p n)) ◁ mu P P R Q) y = (S.H j).map (_ ◁ unit P R Q) v →
      ∃ z, (S.H j).map (borelEval R hF) x - (S.H j).map (_ ◁ eval R F') y = (S.H j).map (cst.map (proper p n d).ι ▷ _) z := by
  let o : Cyc p n →* Aut P := 1
  have hF' : IsEquivariantMap o o F' := fun _ => rfl
  obtain ⟨d, hd⟩ := exists_mark S j (R := (un.obj R).V) (fun _ _ => ⟨1⟩) (hl X ρ).some (hl P o).some (tA R hι (isEquivariantMap_id o)) (tA R hι (isEquivariantMap_id ρ))
    (Action.hom_ext _ _ ((targetSmashMap_comp R (𝟙 _) ι ι (𝟙 _)).trans (targetSmashMap_comp R ι (𝟙 _) (𝟙 _) ι).symm)) (eval R F) (eval R F')
    (eval_inv R hF) (eval_inv R hF') (tmap_comp_eval R ι w)
  refine ⟨d, fun v x y hx hy => ?_⟩
  let i : cst.obj (B (Cyc p n)) ⊗ TT P P R ⟶ borel₂ (TA R o o) := borelIn (TA R o o) (𝟙 (TT P P R)) fun _ => tmap_id_id R
  let i' : cst.obj (B (Cyc p n)) ⊗ MM P P R Q ⟶ borel₂ (MappingConjugationAction R Q o o) := borelIn (MappingConjugationAction R Q o o) (𝟙 (MM P P R Q)) fun _ => mmap_id R Q
  rw [show cst.obj (B (Cyc p n)) ◁ eval R F' = i ≫ borelEval R hF' from rfl, Functor.map_comp]
  refine hd x ((S.H j).map i y) (((ConcreteCategory.isIso_iff_bijective _).1 (S.isIso j (isEqv_borelMap₂ _ (muA R Q o ρ) hμ))).1 ?_)
  rw [map_sq _ (borelMap_tA_comp_borelMap_muA R Q _ _), map_sq _ (borelMap_tA_comp_borelMap_muA R Q _ _), hx, map_sq _ (show i ≫ borelMap (muA R Q o o) = _ ◁ mu P P R Q ≫ i' from rfl), hy,
    ← (S.H j).map_comp_apply _ i']
  refine map_sq _ ?_ v
  exact ap_ext fun _ _ x => Prod.ext (by rfl) (ap_congr (unit_mmap R Q ι) x.2).symm

end ArtinAllFields.GammaSpaceModel.Dual
