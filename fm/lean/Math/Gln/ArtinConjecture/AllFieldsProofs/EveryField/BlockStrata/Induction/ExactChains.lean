import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FiniteLevelNormalSubgroup
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh Function Topology

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {X : Side p K} {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K} {A₁ A : Set (Pos K)} {k : ℕ}

def restrictBlock (B : Blk N M K) (S : Set (Pl K)) : Blk N M K := { B with V := B.V ∩ S }

theorem eps_one {v : Pl K} (h : v ∉ S) {g : GA K M} (e : part S g = g) : eps p {v} R (X.cls g) = 1 := by
  rw [← e, cls_part]
  simp only [eps, MonoidHom.comp_apply, part_part, Set.singleton_inter_eq_empty.2 h]
  simp

theorem parRel_cut : parRel X S δ B = parRel X S δ (restrictBlock B S) := by
  have one {g : GA K M} (h : part S g = g) : (∏ᶠ v ∈ B.V, eps p {v} R (X.cls g) ^ if v ∈ X.P then B.o v else N - M - B.o v)
      = ∏ᶠ v ∈ (restrictBlock B S).V, eps p {v} R (X.cls g) ^ if v ∈ X.P then B.o v else N - M - B.o v := by
    refine finprod_mem_inter_mulSupport_eq _ _ _ (Set.ext fun v => ⟨fun m => ⟨⟨m.1, by_contra fun n => m.2 ?_⟩, m.2⟩, fun m => ⟨m.1.1, m.2⟩⟩)
    simp [eps_one n h]
  have off {b : GA K N} {v : Pl K} (h : v ∉ S) (i j) : ev v ((part S b).val i j) = if i = j then 1 else 0 := by
    change (evG v (part S b)).val i j = _
    simp [h, Matrix.one_apply]
  have idx (v : Pl K) {i j : Fin M} : B.idx v i = B.idx v j ↔ i = j := by simp [Blk.idx, Fin.val_inj]
  ext ⟨b, g, r⟩
  refine exists_congr fun t => ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩
  · have gs : part S g = g := ga_ext fun v => by
      by_cases hs : v ∈ S
      · simp [hs]
      · simp only [evalGL_part, if_neg hs]
        refine Units.ext (Matrix.ext fun i j => ?_)
        by_cases hv : v ∈ B.V
        · refine Eq.trans ?_ (h.block v hv i j)
          rw [off hs]; simp [idx, Matrix.one_apply]
        · have a : part B.V g = g := h.at_
          rw [← a]; simp [hv]
    refine ⟨⟨?_, fun v hv => h.block v hv.1, fun v i k => h.one v i ⟨k.1.1, k.2⟩, fun v i j l n => ?_⟩, e.trans (by rw [one gs]; rfl)⟩
    · show part (B.V ∩ S) g = g
      rw [← part_part, gs, h.at_]
    · by_cases k : B.Has v i ∧ B.Has v j
      · have hs : v ∉ S := fun hs => n ⟨⟨⟨k.1.1, hs⟩, k.1.2⟩, ⟨k.2.1, hs⟩, k.2.2⟩
        rw [off hs, Par.ev_nat, (Par.localValue_eq_iff (x := t i) (y := 1)).2 (Units.ext (h.one v i k.1)), Par.localValue_one]
      · exact h.tri v i j l k
  · have a : part (B.V ∩ S) g = g := h.at_
    have gs : part S g = g := by rw [← a, part_part, ← Set.inter_assoc, Set.inter_comm S, Set.inter_assoc, Set.inter_self]
    have gv : part B.V g = g := by rw [← a, part_part, ← Set.inter_assoc, Set.inter_self]
    refine ⟨⟨gv, fun v hv i j => ?_, fun v i k => ?_, fun v i j l n => h.tri v i j l fun k => n ⟨⟨k.1.1.1, k.1.2⟩, k.2.1.1, k.2.2⟩⟩,
      e.trans (by rw [one gs]; rfl)⟩
    · by_cases hs : v ∈ S
      · exact h.block v ⟨hv, hs⟩ i j
      · rw [off hs]
        change _ = (evG v g).val i j
        rw [← gs]; simp [hs, idx, Matrix.one_apply]
    · by_cases hs : v ∈ S
      · exact h.one v i ⟨⟨k.1, hs⟩, k.2⟩
      · have u := h.tri v i i le_rfl fun m => hs m.1.1.2
        rw [off hs, Par.ev_nat, if_pos rfl, if_pos rfl, ← Par.localValue_one (X := X) (v := v)] at u
        exact congrArg Units.val (Par.localValue_eq_iff.1 u.symm)

variable (hS : IsChar p S δ) {V₁ V V₂ : Rep.{0} R (GA K M)} (f : V₁ ⟶ V) (g : V ⟶ V₂)
include hS

theorem exact_par (h₁ : IsSmoothRep V₁) (h : IsSmoothRep V) (e : Exact f.hom g.hom) :
    Exact (indMap (parRel X S δ B) f) (indMap (parRel X S δ B) g) := by
  rw [parRel_cut]
  exact Par.par_exact X (B := restrictBlock B S) hS.lev.finite hS.nil hS.smooth Set.inter_subset_right f g h₁ h e

theorem surj_par (h₁ : IsSmoothRep V₁) (h : IsSmoothRep V) (su : Surjective f.hom) : Surjective (indMap (parRel X S δ B) f) := fun y =>
  ((exact_par hS f (0 : V ⟶ V) h₁ h fun x => ⟨fun _ => su x, fun _ => rfl⟩) y).1 (Subtype.ext (funext fun _ => rfl))

theorem coef_surj (h₁ : IsSmoothRep V₁) (h : IsSmoothRep V) (su : Surjective f.hom) {F : GA K N → V}
    (m : F ∈ blockCoefficients X S δ B V) : ∃ G ∈ blockCoefficients X S δ B V₁, (f.hom ∘ G : GA K N → V) = F := by
  choose E e using fun V => ExactFreeChains.exists_lattices (S := S) (𝔅 := parRel X S δ B) p V (ExactFreeChains.off_par X δ B)
  obtain ⟨y, hy⟩ := (E V).surjective ⟨F, m⟩
  obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective (indMap (parRel X S δ B) f) (map_zero _) (surj_par hS f h₁ h su) y
  refine ⟨_, (E V₁ x).2, funext fun a => ?_⟩
  show f.hom _ = F a
  rw [← show (E V (x.mapRange (indMap (parRel X S δ B) f) (map_zero _))).1 = F from congrArg Subtype.val hy]
  simp [e]


theorem coef_lift (h₁ : IsSmoothRep V₁) (h : IsSmoothRep V) (ex : Exact f.hom g.hom) {F : GA K N → V}
    (m : F ∈ blockCoefficients X S δ B V) (z : ∀ a, g.hom (F a) = 0) : ∃ G ∈ blockCoefficients X S δ B V₁, (f.hom ∘ G : GA K N → V) = F := by
  choose E e using fun V => ExactFreeChains.exists_lattices (S := S) (𝔅 := parRel X S δ B) p V (ExactFreeChains.off_par X δ B)
  obtain ⟨y, hy⟩ := (E V).surjective ⟨F, m⟩
  have hy' (a) : F a = ((E V y).1 a) := by rw [hy]
  have : y.mapRange (indMap (parRel X S δ B) g) (map_zero _) = 0 :=
    (E V₂).map_eq_zero_iff.1 (Subtype.ext (funext fun a => by
      have := z a
      rw [hy', e] at this
      simpa [e] using this))
  obtain ⟨x, rfl⟩ : y ∈ Set.range (Finsupp.mapRange (indMap (parRel X S δ B) f) (map_zero _)) := by
    rw [Finsupp.range_mapRange]; exact fun l => (exact_par hS f g h₁ h ex _).1 congr($this l)
  exact ⟨_, (E V₁ x).2, funext fun a => by rw [hy']; simp [e]⟩

omit hS in
theorem isUnit_of_mem_parRel : ∀ b ∈ parRel X S δ B, IsUnit b.2.2 := fun _ ⟨_, _, e⟩ => e ▸ Units.isUnit _

omit hS in
theorem valid_psi (V : Rep.{0} R (GA K M)) : (Psi X (blockCoefficients X S δ B V) A₁ A k).Valid :=
  StratumShapiroLemma.valid_flat.res (rad _).subtype Subtype.val_injective

variable (X S δ B A₁ A k) in
abbrev psiMap {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') :
    (Psi X (blockCoefficients X S δ B V) A₁ A k).Ch →ₗ[R] (Psi X (blockCoefficients X S δ B V') A₁ A k).Ch :=
  (Psi X (blockCoefficients X S δ B V) A₁ A k).map (Psi X (blockCoefficients X S δ B V') A₁ A k) id (f.hom ∘ ·)

omit hS in
theorem coef_map {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') {F : GA K N → V} (m : F ∈ blockCoefficients X S δ B V) :
    (f.hom ∘ F : GA K N → V') ∈ blockCoefficients X S δ B V' := by
  obtain ⟨a, b, c, C, k, e⟩ := m
  exact ⟨fun x => (indMap (parRel X S δ B) f ⟨_, a x⟩).2, fun u h x => congrArg f.hom (b u h x),
    c.mono fun _ h x => congrArg f.hom (h x), C, k, fun x h => by simp [e x h]⟩

omit hS in
theorem map_vanish {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') {Z : Set (GA K N)} {F : GA K N → V}
    (m : F ∈ vanish R V Z) : (f.hom ∘ F : GA K N → V') ∈ vanish R V' Z := mem_vanish.2 fun y hy => by
  simp [mem_vanish.1 m y hy]

omit hS in
theorem isMap_psi {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') :
    (Psi X (blockCoefficients X S δ B V) A₁ A k).IsMap (Psi X (blockCoefficients X S δ B V') A₁ A k) id id (f.hom ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add f.hom _ _, fun _ _ _ => funext fun _ => map_smul f.hom _ _⟩
  eqv _ _ _ _ _ := rfl
  sub s _ F m := by
    rw [List.map_id]
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · obtain ⟨m, m'⟩ := (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m
      exact (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V') (A₁ := A₁) (A := A) (k := k) sh).ge ⟨coef_map f m, map_vanish f m'⟩
    · obtain rfl : F = 0 := (Submodule.mem_bot R).1 ((StratumShapiroLemma.sub_neg (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m)
      rw [show (f.hom ∘ (0 : GA K N → V) : GA K N → V') = 0 from funext fun _ => map_zero f.hom]
      exact zero_mem _
  null s _ F _ m := by
    rw [List.map_id]
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · exact (StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V') (A₁ := A₁) (A := A) (k := k) sh).ge (map_vanish f ((StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m))
    · obtain rfl : F = 0 := (Submodule.mem_bot R).1 ((StratumShapiroLemma.null_neg (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m)
      rw [show (f.hom ∘ (0 : GA K N → V) : GA K N → V') = 0 from funext fun _ => map_zero f.hom]
      exact zero_mem _

omit hS in
theorem isHom_psi {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') : IsHom 0 (psiMap X S δ B A₁ A k f) :=
  (isMap_psi f).isHom (valid_psi V) (valid_psi V')

theorem isSES_psiMap (h₁ : IsSmoothRep V₁) (h : IsSmoothRep V) (h₂ : IsSmoothRep V₂) (inj : Injective f.hom) (su : Surjective g.hom)
    (ex : Exact f.hom g.hom) : IsSES (psiMap X S δ B A₁ A k f) (psiMap X S δ B A₁ A k g) where
  left := (isHom_psi f).comm
  right := (isHom_psi g).comm
  dd := (valid_psi V).isDifferentialGraded₂.dd
  inj := by
    rw [← LinearMap.ker_eq_bot, (isMap_psi f).ker (valid_psi V₁) (valid_psi V), eq_bot_iff, Submodule.span_le]
    rintro _ ⟨s, F, m, n, rfl⟩
    refine (Submodule.mem_bot R).2 (Sys.of_null ?_)
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · refine (StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₁) (A₁ := A₁) (A := A) (k := k) sh).ge (mem_vanish.2 fun a ha => inj ?_)
      rw [map_zero]
      exact mem_vanish.1 ((StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le n) a ha
    · rw [(Submodule.mem_bot R).1 ((StratumShapiroLemma.sub_neg (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₁) (A₁ := A₁) (A := A) (k := k) sh).le m)]
      exact zero_mem _
  surj y := by
    induction y using Sys.Ch.ind with
    | of s F m =>
      by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
      · obtain ⟨m, m'⟩ := (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₂) (A₁ := A₁) (A := A) (k := k) sh).le m
        obtain ⟨G, mG, e⟩ := coef_surj hS g h h₂ su m
        have c := ExactFreeChains.cut_mem isUnit_of_mem_parRel mG m
        have mc : (fun a => if F a = 0 then 0 else G a) ∈ (Psi X (blockCoefficients X S δ B V) A₁ A k).sub s :=
          (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).ge ⟨c, mem_vanish.2 fun a ha => if_pos (mem_vanish.1 m' a ha)⟩
        refine ⟨Sys.of _ s _, ((isMap_psi g).map_of mc).trans ?_⟩
        rw [List.map_id]
        refine congrArg _ (funext fun a => ?_)
        by_cases z : F a = 0
        · simp [z]
        · simpa [z] using congrFun e a
      · rw [(Submodule.mem_bot R).1 ((StratumShapiroLemma.sub_neg (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₂) (A₁ := A₁) (A := A) (k := k) sh).le m)]
        exact ⟨0, by rw [map_zero, Sys.of_null (zero_mem _)]⟩
    | add x y a b => obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; exact ⟨x + y, map_add _ _ _⟩
  exact y := by
    refine ⟨fun hy => ?_, ?_⟩
    · suffices le : LinearMap.ker (psiMap X S δ B A₁ A k g) ≤ LinearMap.range (psiMap X S δ B A₁ A k f) from le hy
      rw [(isMap_psi g).ker (valid_psi V) (valid_psi V₂), Submodule.span_le]
      rintro _ ⟨s, F, m, n, rfl⟩
      by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
      · obtain ⟨m₀, m'⟩ := (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m
        have n₀ := mem_vanish.1 ((StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₂) (A₁ := A₁) (A := A) (k := k) sh).le n)
        have c := ExactFreeChains.cut_mem isUnit_of_mem_parRel m₀ (coef_map g m₀)
        obtain ⟨G, mG, e⟩ := coef_lift hS f g h₁ h ex (sub_mem m₀ c) fun a => by
          by_cases z : g.hom (F a) = 0 <;> simp [z]
        have e' (a) : f.hom (G a) = F a - if g.hom (F a) = 0 then 0 else F a := congrFun e a
        have mG' : G ∈ (Psi X (blockCoefficients X S δ B V₁) A₁ A k).sub s :=
          (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V₁) (A₁ := A₁) (A := A) (k := k) sh).ge ⟨mG, mem_vanish.2 fun a ha => inj (by
            rw [e', mem_vanish.1 m' a ha]; simp)⟩
        have mc : (fun a => if g.hom (F a) = 0 then 0 else F a) ∈ (Psi X (blockCoefficients X S δ B V) A₁ A k).sub s :=
          (StratumShapiroLemma.sub_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).ge ⟨c, mem_vanish.2 fun a ha => by
            simp [mem_vanish.1 m' a ha]⟩
        refine ⟨Sys.of _ s G, ?_⟩
        rw [(isMap_psi f).map_of mG', List.map_id, show (f.hom ∘ G : GA K N → V) = F - fun a => if g.hom (F a) = 0 then 0 else F a from e]
        refine (((Psi X (blockCoefficients X S δ B V) A₁ A k).isCo_of.lin s).lm.map_sub ⟨_, m⟩ ⟨_, mc⟩).trans (sub_eq_self.2 (Sys.of_null ?_))
        exact (StratumShapiroLemma.null_pos (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).ge (mem_vanish.2 fun a ha => if_pos (n₀ a ha))
      · rw [(Submodule.mem_bot R).1 ((StratumShapiroLemma.sub_neg (X := X) (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V) (A₁ := A₁) (A := A) (k := k) sh).le m), Sys.of_null (zero_mem _)]
        exact zero_mem _
    · rintro ⟨x, rfl⟩
      induction x using Sys.Ch.ind with
      | of s F m =>
        by_cases ne : s = []
        · subst ne; simp
        · rw [(isMap_psi f).map_of m, (isMap_psi g).map_of ((isMap_psi f).sub s ne F m)]
          exact Sys.of_null (by
            rw [show (g.hom ∘ f.hom ∘ F : GA K N → V₂) = 0 from funext fun a => ex.apply_apply_eq_zero (F a)]
            exact zero_mem _)
      | add x y a b => simp only [map_add, a, b, add_zero]

omit [Fact p.Prime] [Algebra ℤ_[p] R] hS in
theorem cind_exact_of_smooth {T : Set (Pl K)} {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) {U W : Rep.{0} R J} {W' : Rep.{0} R J} (i : U ⟶ W) (q : W ⟶ W')
    (sU : IsSmoothRep U) (sW : IsSmoothRep W) (sW' : IsSmoothRep W') (inj : Injective i.hom) (su : Surjective q.hom) (ex : Exact i.hom q.hom) :
    Injective ((compactInductionFunctor R T J).map i).hom ∧ Surjective ((compactInductionFunctor R T J).map q).hom ∧
      Exact ((compactInductionFunctor R T J).map i).hom ((compactInductionFunctor R T J).map q).hom := by
  obtain ⟨C, hC⟩ := Par.exists_sum hJ
  obtain ⟨E₁, h₁⟩ := hC R U sU
  obtain ⟨E, h⟩ := hC R W sW
  obtain ⟨E₂, h₂⟩ := hC R W' sW'
  refine ⟨fun x y e => Subtype.ext (funext fun a => inj (congrFun (congrArg Subtype.val e) a)), fun y => ?_, fun y => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := Finsupp.mapRange_surjective q.hom (map_zero _) su (E₂ y)
    refine ⟨E.symm z, E₂.injective (Finsupp.ext fun c => ?_)⟩
    rw [h₂, ← hz, Finsupp.mapRange_apply, ← E.apply_symm_apply z, h]
    simp

  · have : E y ∈ Set.range (Finsupp.mapRange i.hom (map_zero _)) := by
      rw [Finsupp.range_mapRange]
      exact fun c => (ex _).1 (by rw [h]; exact congrFun (congrArg Subtype.val z) c)
    obtain ⟨x, hx⟩ := this
    refine ⟨E₁.symm x, E.injective (Finsupp.ext fun c => ?_)⟩
    rw [h, ← hx, Finsupp.mapRange_apply, ← E₁.apply_symm_apply x, h₁]
    simp

  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun a => ex.apply_apply_eq_zero (x.1 a))

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FiniteLevelNormalSubgroup
