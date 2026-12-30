import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


section LiftAux
variable {A : Type} [CommRing A]

theorem lift_smul_top {M N : ModuleCat A} (f : M ⟶ N) (𝔠 : Ideal A) {v : M} (hv : v ∈ 𝔠 • (⊤ : Submodule A M)) :
    f.hom v ∈ 𝔠 • (⊤ : Submodule A N) :=
  Submodule.smul_top_le_comap_smul_top 𝔠 f.hom hv

theorem lift_ap {M N : ModuleCat A} {f g : M ⟶ N} (h : f = g) (v : M) : f.hom v = g.hom v := by rw [h]

theorem lift_comm_apply {X Y : Cx A} (f : X ⟶ Y) (i j : ℤ) (v : X.X i) :
    (Y.d i j).hom ((f.f i).hom v) = (f.f j).hom ((X.d i j).hom v) := by
  have := lift_ap (f.comm i j) v
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem lift_cyc_map {X Y : Cx A} (f : X ⟶ Y) (𝔠 : Ideal A) (i : ℤ) {v : X.X i} (hv : v ∈ cyc X 𝔠 i) :
    (f.f i).hom v ∈ cyc Y 𝔠 i := by
  change (Y.d i (i + 1)).hom ((f.f i).hom v) ∈ 𝔠 • (⊤ : Submodule A (Y.X (i + 1)))
  rw [lift_comm_apply]
  exact lift_smul_top (f.f (i + 1)) 𝔠 hv

theorem hom_apply_mem_boundaries {X Y : Cx A} (f : X ⟶ Y) (𝔠 : Ideal A) (i : ℤ) {v : X.X i} (hv : v ∈ boundary₂ X 𝔠 i) :
    (f.f i).hom v ∈ boundary₂ Y 𝔠 i := by
  obtain ⟨p, hp, r, hr, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (lift_smul_top (f.f i) 𝔠 hr))
  obtain ⟨t, rfl⟩ := hp
  exact ⟨(f.f (i - 1)).hom t, lift_comm_apply f (i - 1) i t⟩

theorem lift_step (𝔠 : Ideal A) {P Q R : Cx A} (ι : P ⟶ Q) (π : Q ⟶ R) (hιπ : ι ≫ π = 0)
    (sp : ∀ k, ∃ (r : Q.X k ⟶ P.X k) (s : R.X k ⟶ Q.X k), ι.f k ≫ r = 𝟙 _ ∧ s ≫ π.f k = 𝟙 _ ∧ r ≫ ι.f k + π.f k ≫ s = 𝟙 _)
    (uP : P ⟶ P) (uQ : Q ⟶ Q) (uR : R ⟶ R) (cι : uP ≫ ι = ι ≫ uQ) (cπ : uQ ≫ π = π ≫ uR) (m : ℤ)
    (a : P.X (m + 1) ⟶ P.X m) (b : P.X (m + 1 + 1) ⟶ P.X (m + 1))
    (hu : uP.f (m + 1) = a ≫ P.d m (m + 1) + P.d (m + 1) (m + 1 + 1) ≫ b)
    (y : R.X m) (hy : y ∈ cyc R 𝔠 m) :
    ∃ x ∈ cyc Q 𝔠 m, (π.f m).hom x = (uR.f m).hom y := by
  obtain ⟨r0, s0, -, hs0, -⟩ := sp m
  obtain ⟨r1, s1, -, hs1, hrs1⟩ := sp (m + 1)
  obtain ⟨r2, s2, hr2, -, -⟩ := sp (m + 1 + 1)
  have dy : (R.d m (m + 1)).hom y ∈ 𝔠 • (⊤ : Submodule A (R.X (m + 1))) := hy
  have πs0 : ∀ v, (π.f m).hom (s0.hom v) = v := fun v => by simpa using lift_ap hs0 v
  have πs1 : ∀ v, (π.f (m + 1)).hom (s1.hom v) = v := fun v => by simpa using lift_ap hs1 v
  have rs1 : ∀ v, (ι.f (m + 1)).hom (r1.hom v) + s1.hom ((π.f (m + 1)).hom v) = v := fun v => by
    simpa using lift_ap hrs1 v
  have ri2 : ∀ v, r2.hom ((ι.f (m + 1 + 1)).hom v) = v := fun v => by simpa using lift_ap hr2 v
  have πι : ∀ k v, (π.f k).hom ((ι.f k).hom v) = 0 := fun k v => by
    simpa using lift_ap (congrArg (fun g => g.f k) hιπ) v
  have ιu : ∀ k v, (ι.f k).hom ((uP.f k).hom v) = (uQ.f k).hom ((ι.f k).hom v) := fun k v => by
    simpa using lift_ap (congrArg (fun g => g.f k) cι) v
  have πu : ∀ k v, (π.f k).hom ((uQ.f k).hom v) = (uR.f k).hom ((π.f k).hom v) := fun k v => by
    simpa using lift_ap (congrArg (fun g => g.f k) cπ) v
  have dd : ∀ (X : Cx A) (i j k : ℤ) (v : X.X i), (X.d j k).hom ((X.d i j).hom v) = 0 := fun X i j k v => by
    have := lift_ap (X.d_comp_d i j k) v
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this
  have pe : (π.f (m + 1)).hom ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y)) = 0 := by
    rw [map_sub, πs1, ← lift_comm_apply, πs0, sub_self]
  have ιβ : (ι.f (m + 1)).hom (r1.hom ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y))) =
      (Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y) := by
    have := rs1 ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y))
    rwa [pe, map_zero, add_zero] at this
  have dβ : (P.d (m + 1) (m + 1 + 1)).hom (r1.hom ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y)))
      ∈ 𝔠 • (⊤ : Submodule A (P.X (m + 1 + 1))) := by
    rw [← ri2 ((P.d (m + 1) (m + 1 + 1)).hom _), ← lift_comm_apply, ιβ, map_sub, dd, zero_sub, map_neg]
    exact neg_mem (lift_smul_top (s1 ≫ Q.d (m + 1) (m + 1 + 1) ≫ r2) 𝔠 dy)
  have hub : ∀ v, (uP.f (m + 1)).hom v = (P.d m (m + 1)).hom (a.hom v) + b.hom ((P.d (m + 1) (m + 1 + 1)).hom v) := fun v => by
    rw [hu]; simp
  have e1 : (Q.d m (m + 1)).hom (s0.hom y) = (ι.f (m + 1)).hom (r1.hom ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y))) + s1.hom ((R.d m (m + 1)).hom y) := by
    rw [ιβ, sub_add_cancel]
  generalize r1.hom ((Q.d m (m + 1)).hom (s0.hom y) - s1.hom ((R.d m (m + 1)).hom y)) = β at ιβ dβ e1
  refine ⟨(uQ.f m).hom (s0.hom y) - (ι.f m).hom (a.hom β), ?_, ?_⟩
  · change (Q.d m (m + 1)).hom _ ∈ 𝔠 • (⊤ : Submodule A (Q.X (m + 1)))
    have key : (Q.d m (m + 1)).hom ((uQ.f m).hom (s0.hom y) - (ι.f m).hom (a.hom β)) =
        (ι.f (m + 1)).hom (b.hom ((P.d (m + 1) (m + 1 + 1)).hom β)) +
          (uQ.f (m + 1)).hom (s1.hom ((R.d m (m + 1)).hom y)) := by
      rw [map_sub, lift_comm_apply, lift_comm_apply, e1, map_add, ← ιu, hub, map_add]
      abel
    rw [key]
    exact add_mem (lift_smul_top (ι.f (m + 1)) 𝔠 (lift_smul_top b 𝔠 dβ)) (lift_smul_top (s1 ≫ uQ.f (m + 1)) 𝔠 dy)
  · rw [map_sub, πι, sub_zero, πu, πs0]

end LiftAux
section LiftTail
variable {𝔒 : Type} [CommRing 𝔒]

theorem lift_tail_split (𝕄 : Tail 𝔒) {X Y Z : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSplit f g) :
    𝕄.cx.map f ≫ 𝕄.cx.map g = 0 ∧ ∀ k, ∃ (r : (𝕄.cx.obj Y).X k ⟶ (𝕄.cx.obj X).X k) (s : (𝕄.cx.obj Z).X k ⟶ (𝕄.cx.obj Y).X k),
      (𝕄.cx.map f).f k ≫ r = 𝟙 _ ∧ s ≫ (𝕄.cx.map g).f k = 𝟙 _ ∧ r ≫ (𝕄.cx.map f).f k + (𝕄.cx.map g).f k ≫ s = 𝟙 _ := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [← Functor.map_comp, h0, Functor.map_zero], fun k => ?_⟩
  obtain ⟨r, s, e1, e2, e3⟩ := h1 k
  refine ⟨𝕄.G.map r, 𝕄.G.map s, ?_, ?_, ?_⟩
  · change 𝕄.G.map (f.f k) ≫ 𝕄.G.map r = 𝟙 (𝕄.G.obj (X.X k))
    rw [← Functor.map_comp, e1, CategoryTheory.Functor.map_id]
  · change 𝕄.G.map s ≫ 𝕄.G.map (g.f k) = 𝟙 (𝕄.G.obj (Z.X k))
    rw [← Functor.map_comp, e2, CategoryTheory.Functor.map_id]
  · change 𝕄.G.map r ≫ 𝕄.G.map (f.f k) + 𝕄.G.map (g.f k) ≫ 𝕄.G.map s = 𝟙 (𝕄.G.obj (Y.X k))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, e3, CategoryTheory.Functor.map_id]

theorem lift_tail_null (𝕄 : Tail 𝔒) {Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (f : Y ⟶ Y) (m : ℤ) (h : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) f (m + 1) 0) :
    ∃ (a : (𝕄.cx.obj Y).X (m + 1) ⟶ (𝕄.cx.obj Y).X m) (b : (𝕄.cx.obj Y).X (m + 1 + 1) ⟶ (𝕄.cx.obj Y).X (m + 1)),
      (𝕄.cx.map f).f (m + 1) = a ≫ (𝕄.cx.obj Y).d m (m + 1) + (𝕄.cx.obj Y).d (m + 1) (m + 1 + 1) ≫ b := by
  obtain ⟨h, hh, a, b, s, t, e⟩ := h
  have hst : s ≫ t = 0 := by
    ext v
    have : s.hom v = 0 := Subsingleton.elim _ _
    simp [this]
  have ker : RingHom.ker (RingHom.id (DiscRing₂ 𝔒)) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [ker, Submodule.bot_smul, Submodule.mem_bot, hst, sub_zero, sub_sub, sub_eq_zero] at e
  rw [RingHom.id_apply] at hh
  obtain ⟨h', rfl⟩ := hh
  have e' : f.f (m + 1) = (↑h'⁻¹ : DiscRing₂ 𝔒) • (a ≫ Y.d (m + 1 - 1) (m + 1) + Y.d (m + 1) (m + 1 + 1) ≫ b) := by
    rw [← e, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨a', ha'⟩ : ∃ a' : (𝕄.cx.obj Y).X (m + 1) ⟶ (𝕄.cx.obj Y).X (m + 1 - 1), a' = 𝕄.G.map a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (𝕄.cx.obj Y).X (m + 1 + 1) ⟶ (𝕄.cx.obj Y).X (m + 1), b' = 𝕄.G.map b := ⟨_, rfl⟩
  refine ⟨(↑h'⁻¹ : DiscRing₂ 𝔒) • (a' ≫ ((𝕄.cx.obj Y).XIsoOfEq (by omega : m + 1 - 1 = m)).hom), (↑h'⁻¹ : DiscRing₂ 𝔒) • b', ?_⟩
  have E : (𝕄.cx.map f).f (m + 1) = (↑h'⁻¹ : DiscRing₂ 𝔒) • (a' ≫ (𝕄.cx.obj Y).d (m + 1 - 1) (m + 1) +
      (𝕄.cx.obj Y).d (m + 1) (m + 1 + 1) ≫ b') := by
    subst ha' hb'
    rw [Functor.mapHomologicalComplex_map_f, e', Functor.map_smul, Functor.map_add, Functor.map_comp, Functor.map_comp]
    rfl
  rw [E, ← (𝕄.cx.obj Y).XIsoOfEq_hom_comp_d (by omega : m + 1 - 1 = m), smul_add, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]

theorem lift_tail_carries (𝕄 : Tail 𝔒) {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {Y Y' : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} {f : Y ⟶ Y'}
    {oY : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y} {oY' : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y'} (c : Carries f oY oY') (T : 𝔄) :
    𝕄.cx.map (oY T) ≫ 𝕄.cx.map f = 𝕄.cx.map f ≫ 𝕄.cx.map (oY' T) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c T]

theorem lift_tail_carries_apply (𝕄 : Tail 𝔒) {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {Y Y' : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} {f : Y ⟶ Y'}
    {oY : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y} {oY' : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y'} (c : Carries f oY oY') (T : 𝔄) (k : ℤ) (v : (𝕄.cx.obj Y).X k) :
    ((𝕄.cx.map f).f k).hom (((𝕄.cx.map (oY T)).f k).hom v) = ((𝕄.cx.map (oY' T)).f k).hom (((𝕄.cx.map f).f k).hom v) := by
  have := lift_ap (congrArg (fun g => g.f k) (lift_tail_carries 𝕄 c T)) v
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem lift_tail_mul_apply (𝕄 : Tail 𝔒) {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)}
    (oY : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y) (S T : 𝔄) (k : ℤ) (v : (𝕄.cx.obj Y).X k) :
    ((𝕄.cx.map (oY (S * T))).f k).hom v = ((𝕄.cx.map (oY S)).f k).hom (((𝕄.cx.map (oY T)).f k).hom v) := by
  rw [map_mul, End.mul_def, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

end LiftTail

theorem lift_nil {𝔒 : Type} [CommRing 𝔒] {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] (𝕄 : Tail 𝔒) (𝔟 : Ideal (DiscRing₂ 𝔒))
    {B W Xc B' C' : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} {i : B ⟶ W} {q : W ⟶ Xc} {i' : B' ⟶ Xc} {q' : Xc ⟶ C'}
    (sp : IsSplit i q) (sp' : IsSplit i' q')
    {opB : 𝔄 →ₐ[DiscRing₂ 𝔒] End B} {opW : 𝔄 →ₐ[DiscRing₂ 𝔒] End W} {opX : 𝔄 →ₐ[DiscRing₂ 𝔒] End Xc} {opB' : 𝔄 →ₐ[DiscRing₂ 𝔒] End B'}
    {opC : 𝔄 →ₐ[DiscRing₂ 𝔒] End C'} (ci : Carries i opB opW) (cq : Carries q opW opX) (ci' : Carries i' opB' opX) (cq' : Carries q' opX opC)
    (u z : 𝔄) (m : ℤ) (hB : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (opB u) (m + 1) 0) (hB' : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (opB' u) (m + 1) 0)
    (nil : NilOn 𝔟 (𝕄.cx.map q) (𝕄.cx.map (opX z))) (b : 𝔄) (j : ℕ) (y : (𝕄.cx.obj C').X m) (hy : y ∈ cyc (𝕄.cx.obj C') (𝔟 ^ j) m) :
    ∃ n : ℕ, ((𝕄.cx.map (opC (z ^ n * b * (u * u)))).f m).hom y ∈ boundary₂ (𝕄.cx.obj C') (𝔟 ^ j) m := by
  obtain ⟨h0, sp0⟩ := lift_tail_split 𝕄 sp
  obtain ⟨h0', sp0'⟩ := lift_tail_split 𝕄 sp'
  obtain ⟨a₁, b₁, hab⟩ := lift_tail_null 𝕄 (opB u) m hB
  obtain ⟨a₂, b₂, hab'⟩ := lift_tail_null 𝕄 (opB' u) m hB'
  obtain ⟨x', hx', qx'⟩ := lift_step (𝔟 ^ j) (𝕄.cx.map i') (𝕄.cx.map q') h0' sp0' (𝕄.cx.map (opB' u)) (𝕄.cx.map (opX u))
    (𝕄.cx.map (opC u)) (lift_tail_carries 𝕄 ci' u) (lift_tail_carries 𝕄 cq' u) m a₂ b₂ hab' y hy
  obtain ⟨w, hw, qw⟩ := lift_step (𝔟 ^ j) (𝕄.cx.map i) (𝕄.cx.map q) h0 sp0 (𝕄.cx.map (opB u)) (𝕄.cx.map (opW u))
    (𝕄.cx.map (opX u)) (lift_tail_carries 𝕄 ci u) (lift_tail_carries 𝕄 cq u) m a₁ b₁ hab x' hx'
  obtain ⟨n, hn⟩ := nil j m _ (lift_cyc_map (𝕄.cx.map (opW b)) (𝔟 ^ j) m hw)
  refine ⟨n, ?_⟩
  have hpow : (show End (𝕄.cx.obj Xc) from 𝕄.cx.map (opX z)) ^ n = 𝕄.cx.map (opX (z ^ n)) := by
    rw [map_pow]
    exact (map_pow (𝕄.cx.mapEnd Xc) (opX z) n).symm
  have key := hom_apply_mem_boundaries (𝕄.cx.map q') (𝔟 ^ j) m hn
  rw [hpow, lift_tail_carries_apply 𝕄 cq b, qw, ← lift_tail_mul_apply, ← lift_tail_mul_apply, lift_tail_carries_apply 𝕄 cq',
    qx', ← lift_tail_mul_apply, mul_assoc (z ^ n * b) u u] at key
  exact key


end ArtinAllFieldsProofs.FiniteSlopeHomology
