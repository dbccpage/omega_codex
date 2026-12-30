import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.DepthAcyclicity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.Presentations
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.AlgClass
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' F F' G : (J → ℂ) → ℂ} {X X' : Set (J → ℂ)}
variable [DecidableEq J] [Nonempty J] {d : ℕ} (o : Fin d ≃ J) {α α' : Frac J} {a a' : Fin d → (J → ℂ) → ℂ}
  {Γ : Type} [Group Γ] {ρ : Γ →* GL J ℂ} {I : Type} [MulAction Γ I] (A : Atlas ρ I) {c c' : List I → (J → ℂ) → ℂ}
  {t : I → Fin d → (J → ℂ) → ℂ}

abbrev Pres (α X F a) := IsPres o (tors A.L) A.Z α X F a

abbrev Sym (c : List I → (J → ℂ) → ℂ) (X : Set (J → ℂ)) (F : (J → ℂ) → ℂ) (a : Fin d → (J → ℂ) → ℂ) : Prop :=
  HasSymbol (fun s => natAlg (tors A.L) (X ∩ meet A.U s)) (fun s => X ∩ meet A.U s) c F a

structure IsUnitIdealRelation (X : Set (J → ℂ)) (a : Fin d → (J → ℂ) → ℂ) (t : I → Fin d → (J → ℂ) → ℂ) : Prop where
  mem : ∀ i j, t i j ∈ natAlg (tors A.L) (X ∩ meet A.U [i])
  one : ∀ i, ∀ z ∈ X ∩ meet A.U [i], ∑ j, t i j z * a j z = 1

def Rep (α : Frac J) (c : List I → (J → ℂ) → ℂ) : Prop :=
  c ∈ cechCocycles (sheaf A.L A.kill) univ A.U d ∧ ∃ X F a, Pres o A α X F a ∧ Sym A c X F a

variable {o A}

theorem exists_t' (h : Pres o A α X F a) (B : Lev A.L) (hX : IsAff B.1 X) (ha : ∀ i, IsReg B.1 X (a i)) :
    ∃ t, IsUnitIdealRelation A X a t ∧ ∀ i j, IsReg B.1 (X ∩ meet A.U [i]) (t i j) := by
  have aff := fun i => aff_meet hX (fun i => B.aff (A.aff i)) [i]
  choose r t reg e using fun i => (Variety.exists_pow_eq (aff i) (fun j => (ha j).subset inter_subset_left) ((aff i).isReg_const 1)
    fun z hz h0 => ((mem_cover A).1 ⟨i, by simpa using hz.2⟩ (h.zeros z hz.1 h0)).elim).exists
  exact ⟨t, ⟨fun i j => (reg i j).mem_natAlg B.2.2, fun i z hz => (e i z hz).trans (one_pow _)⟩, reg⟩

theorem exists_t (h : Pres o A α X F a) : ∃ t, IsUnitIdealRelation A X a t :=
  let ⟨B, x, y⟩ := (pres_lev (lat A) h).exists; (exists_t' h B x y).imp fun _ h => h.1

theorem IsUnitIdealRelation.sym_iff (h : IsUnitIdealRelation A X a t) (hF : F ∈ natAlg (tors A.L) X) :
    Sym A c X F a ↔ c - (fun s => F * cf t s) ∈ bd (nat A.L) X A.U d := by
  refine ⟨fun k => ?_, fun ⟨e, e1, e2⟩ => ⟨t, e, h.mem, h.one, e1, fun v z hz => ?_⟩⟩
  · obtain ⟨e, e1, e2⟩ := HasSymbol.change (fun _ _ h _ m => natAlg_anti (sub_meet h) m) (fun _ _ => sub_meet) k
      (natAlg_anti inter_subset_left hF) h.mem h.one
    exact ⟨e, e1, fun s l z hz => by simp [e2 s l z hz, cauchyFantappie_apply]⟩
  · rw [← e2 _ (by simp) z hz, Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, cauchyFantappie_apply, cauchyFantappie_ofFn_eq_det, add_sub_cancel]

theorem IsUnitIdealRelation.mul_coeff_mem_cechCocycles (h : IsUnitIdealRelation A X a t) (hF : F ∈ natAlg (tors A.L) X) : (fun s => F * cf t s) ∈ cechCocycles (nat A.L) X A.U d :=
  ⟨fun s _ => Subalgebra.mul_mem _ (natAlg_anti inter_subset_left hF) (cauchyFantappie_mem fun i hi j => natAlg_anti (sub_meet (by simpa)) (h.mem i j)),
    fun s l z hz => by
      simp only [cob_apply, Pi.mul_apply, cauchyFantappie_apply, cob_mul]
      exact mul_eq_zero_of_right _ (coboundary_cauchyFantappie_eq_zero l fun i hi => h.one i z (sub_meet (by simpa) hz))⟩

theorem sym_transform (h : Pres o A α X F a) (h' : Pres o A α' X F' a') (C : Matrix (Fin d) (Fin d) ((J → ℂ) → ℂ))
    (hC : ∀ i j, C i j ∈ natAlg (tors A.L) X) (e : ∀ i, EqOn (a' i) ((C *ᵥ a) i) X) : Sym A c X (F * C.det) a' ↔ Sym A c X F a :=
  let ⟨_, ht⟩ := exists_t h'
  HasSymbol.transform (fun _ _ h _ m => natAlg_anti (sub_meet h) m) (fun _ _ => sub_meet) (natAlg_anti inter_subset_left h.mem) C
    (fun i j => natAlg_anti inter_subset_left (hC i j)) (fun _ hz i => e i hz.1) ht.mem ht.one

theorem pres_mem (h : Pres o A α X F a) (i) : a i ∈ natAlg (tors A.L) X := let ⟨_, e, _, r⟩ := h.reg; (r i).mem_natAlg e

theorem sym_zero (h : Pres o A 0 X F a) : Sym A 0 X F a := by
  obtain ⟨r, G, hG, e⟩ := h.of_zero
  obtain ⟨t, ht⟩ := exists_t (h.pow r)
  rw [← sym_transform h (h.pow r) (Matrix.diagonal fun i => a i ^ r)
    (fun i j => by rw [diagonal_apply]; split_ifs; exacts [pow_mem (pres_mem h i) r, zero_mem _])
    fun i z _ => by rw [mulVec_diagonal, pow_succ], det_diagonal, ht.sym_iff (h.pow r).mem]
  have hS : ∀ ⦃s t : List I⦄, s ⊆ t → ∀ f ∈ natAlg (tors A.L) (X ∩ meet A.U s), f ∈ natAlg (tors A.L) (X ∩ meet A.U t) :=
    fun _ _ h _ m => natAlg_anti (sub_meet h) m
  have := fun i => (ht.sym_iff (mul_mem (hG i) (pres_mem (h.pow r) i))).1
    (HasSymbol.mul hS (HasSymbol.self (U := fun s => X ∩ meet A.U s) hS (fun _ _ => sub_meet) ht.mem ht.one i)
      (natAlg_anti inter_subset_left (hG i)))
  refine bd_congr (sum_mem fun i (_ : i ∈ Finset.univ) => this i) fun s _ z hz => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, e hz.1]
  simp [Finset.sum_mul]

theorem sym_lin (h : Pres o A α X F a) (h' : Pres o A α' X F' a) (x : Sym A c X F a) (y : Sym A c' X F' a) (k : ℂ) :
    Sym A (k • c + c') X (k • F + F') a := by
  obtain ⟨t, ht⟩ := exists_t h
  refine (ht.sym_iff (h.add h' k).mem).2 (bd_congr (add_mem (Submodule.smul_mem _ k ((ht.sym_iff h.mem).1 x))
    ((ht.sym_iff h'.mem).1 y)) fun s _ z _ => ?_)
  simp; ring

theorem sym_congr (h : Pres o A α X F a) (h' : Pres o A α X F' a) (x : Sym A c X F a) : Sym A c X F' a := by
  have : Pres o A 0 X (-F + F') a := by simpa using h.add h' (-1)
  simpa using sym_lin h this x (sym_zero this) 1

theorem sym_same (h : Pres o A α X F a) (h' : Pres o A α X F' a') (h0 : ∀ z ∈ A.Z, ∀ i, a' i z = 0) :
    ∀ᶠ r : ℕ in atTop, Sym A c X F a ↔ Sym A c X (F' * ∏ i, a' i ^ r) fun i => a' i ^ (r + 1) := by
  obtain ⟨B, x, y⟩ := ((pres_lev (lat A) h).and (pres_lev (lat A) h')).exists
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_all.2 fun i =>
    Variety.exists_pow_eq x.1 x.2 (y.2 i) fun z hz e => h0 z (h.zeros z hz e) i)] with r hr
  choose C reg e using hr
  have hC : ∀ i j, Matrix.of C i j ∈ natAlg (tors A.L) X := fun i j => (reg i j).mem_natAlg B.2.2
  have e : ∀ i, EqOn (a' i ^ (r + 1)) ((Matrix.of C *ᵥ a) i) X := fun i z hz => by simp [mulVec, dotProduct, e i z hz]
  have k := h.transform (h'.pow r) _ hC e
  rw [← sym_transform h (h'.pow r) _ hC e]
  exact ⟨sym_congr k (h'.pow r), sym_congr (h'.pow r) k⟩

theorem cover_option (h : A.Z ⊆ X) (z) : ∃ i, z ∈ Option.elim' X A.U i :=
  Option.exists.2 ((em (z ∈ A.Z)).imp (@h z) (mem_cover A).2)

theorem d_ne (o : Fin d ≃ J) : d ≠ 0 := (o.symm (Classical.arbitrary J)).pos.ne'

theorem sym_shrink (hc : c ∈ cechCocycles (sheaf A.L A.kill) univ A.U d) (h : Pres o A α X F a) (h' : Pres o A α X' F a) (le : X' ⊆ X) :
    Sym A c X F a ↔ Sym A c X' F a := by
  obtain ⟨t, ht⟩ := exists_t h
  have ht' : IsUnitIdealRelation A X' a t := ⟨fun i j => natAlg_anti (inter_subset_inter_left _ le) (ht.mem i j), fun i z hz => ht.one i z ⟨le hz.1, hz.2⟩⟩
  rw [ht.sym_iff h.mem, ht'.sym_iff h'.mem]
  refine ⟨fun h => bd_anti nat_anti le h, mayer_inj nat_anti (d_ne o) le ?_
    (sub_mem (cechCocycles_anti nat_anti (subset_univ _) (cechCocycles_mono (fun _ => inf_le_left) hc)) (ht.mul_coeff_mem_cechCocycles h.mem))⟩
  obtain ⟨B, x, y⟩ := ((pres_lev (lat A) h).and (pres_lev (lat A) h')).exists
  rw [show nat A.L = nat B.1 by unfold nat; rw [B.2.2]]
  exact ex_nat x.1 (Option.forall.2 ⟨y.1, fun i => B.aff (A.aff i)⟩) ∅ (fun z _ => .inl (cover_option h'.subset z)) (.inl rfl)

theorem Rep.sym (hα : α ∈ A.fracs) (hc : Rep o A α c) (h : Pres o A α X F a) : Sym A c X F a := by
  obtain ⟨X', F', a', h', h0⟩ : ∃ X F a, Pres o A α X F a ∧ ∀ z ∈ A.Z, ∀ i, a i z = 0 := by
    obtain ⟨X, a, -, -, -, h0, k⟩ := exists_pres o A
    obtain ⟨n, F, h⟩ := (k α hα).exists
    exact ⟨X, F, _, h, fun z hz i => by simp [h0 z hz, n.factorial_ne_zero]⟩
  have key : ∀ {X F a}, Pres o A α X F a → (Sym A c X F a ↔ Sym A c X' F' a') := fun h => by
    have k := pres_inter (lat A) h h'
    have k' := pres_inter (lat A) h' h
    rw [inter_comm] at k'
    obtain ⟨r, x, y⟩ := ((sym_same (c := c) k k' h0).and (sym_same (c := c) k' k' h0)).exists
    rw [sym_shrink hc.1 h k inter_subset_left, sym_shrink hc.1 h' k' inter_subset_right, x, y]
  obtain ⟨_, _, _, x, y⟩ := hc.2
  exact (key h).2 ((key x).1 y)

def funRep : Representation ℂ (GL J ℂ) ((J → ℂ) → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (g⁻¹.val *ᵥ ·)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

def pushRep : Representation ℂ (GL J ℂ) (Frac J) where
  toFun := push
  map_one' := by ext; simp [push]
  map_mul' _ _ := by ext; simp [push, mul_assoc]

theorem meet_smul (γ : Γ) (s : List I) :
    ((ρ γ).val *ᵥ ·) ⁻¹' X ∩ meet A.U s ⊆ ((ρ γ).val *ᵥ ·) ⁻¹' (X ∩ meet A.U (s.map (γ • ·))) :=
  fun z hz => ⟨hz.1, by rw [meet_map]; exact fun i hi => A.U_smul γ i z (hz.2 i hi)⟩

theorem nat_smul (γ : Γ) {s : List I} (h : F ∈ natAlg (tors A.L) (X ∩ meet A.U (s.map (γ • ·)))) :
    (fun z => F ((ρ γ).val *ᵥ z)) ∈ natAlg (tors A.L) (((ρ γ).val *ᵥ ·) ⁻¹' X ∩ meet A.U s) :=
  natAlg_anti (meet_smul γ s) (by simpa only [preimage_tors] using nat_pull (ρ γ) h)

theorem sheaf_smul (γ : Γ) {s : List I} (h : F ∈ sheaf A.L A.kill (univ ∩ meet A.U (s.map (γ • ·)))) :
    (fun z => F ((ρ γ).val *ᵥ z)) ∈ sheaf A.L A.kill (univ ∩ meet A.U s) := by
  have h1 := nat_smul (A := A) (X := univ) (F := F) γ (s := s) h.1
  rw [preimage_univ] at h1
  refine ⟨h1, fun ν hν => (h.2 _ (A.kill_smul γ ν hν)).mono fun r hr z hz => ?_⟩
  have := conv_pull (ρ γ) .id ν F r
  simp only [LinearMap.id_apply] at this
  rw [this]; exact hr _ (meet_smul (X := univ) γ s hz)

theorem Rep.smul (h : Rep o A α c) (γ : Γ) : Rep o A (push (ρ γ) α) fun s z => c (s.map (γ⁻¹ • ·)) ((ρ γ)⁻¹.val *ᵥ z) := by
  obtain ⟨hc, X, F, a, h, t, e, t1, t2, e1, e2⟩ := h
  have k := pres_push (ρ γ) h
  rw [← map_inv] at k ⊢
  rw [preimage_tors, preimage_Z] at k
  generalize γ⁻¹ = δ at *
  refine ⟨⟨fun s l => sheaf_smul δ (hc.1 _ (by simpa)), fun s l z hz => ?_⟩, _, _, _, k, fun i j z => t (δ • i) j ((ρ δ).val *ᵥ z),
    fun s z => e (s.map (δ • ·)) ((ρ δ).val *ᵥ z), fun i j => nat_smul δ (t1 _ j), fun i z hz => t2 _ _ (meet_smul δ [i] hz),
    fun s l => nat_smul δ (e1 _ (by simpa)), fun v z hz => ?_⟩
  · simpa only [cob_apply, cob_map] using hc.2 _ (by simpa) _ (meet_smul (X := univ) δ s hz)
  · have := e2 ((δ • ·) ∘ v) _ (by rw [← List.map_ofFn]; exact meet_smul δ _ hz)
    rw [← List.map_ofFn, cob_map] at this
    simpa only [cob_apply, Function.comp_apply] using this

theorem presheaf {P : Set (J → ℂ) → Submodule ℂ ((J → ℂ) → ℂ)} (hP : Antitone P) (h0 : ∀ F ∈ P univ, F = 0)
    (h : ∀ (γ : Γ) (s : List I), ∀ F ∈ P (univ ∩ meet A.U (s.map (γ • ·))), (fun z => F ((ρ γ).val *ᵥ z)) ∈ P (univ ∩ meet A.U s)) :
    IsPresheaf (funRep.comp ρ) fun s => (P (univ ∩ meet A.U s)).toAddSubgroup :=
  ⟨by simpa using h0, fun _ _ h => hP (sub_meet h), fun γ s F hF => by
    have := h γ⁻¹ (s.map (γ • ·)) F (by simpa [Function.comp_def] using hF)
    rwa [map_inv] at this⟩

variable (o A) in
theorem exists_rep : ∃ c : List I → Frac J →ₗ[ℂ] (J → ℂ) → ℂ,
    (∀ (γ : Γ) s α, c (s.map (γ • ·)) (push (ρ γ) α) = funRep (ρ γ) (c s α)) ∧ ∀ α ∈ A.fracs, Rep o A α fun s => c s α := by
  obtain ⟨X, a, aff, ZX, reg, -, pres⟩ := exists_pres o A
  have le := fun s => null_le_sheaf A.kill_mem (IsUnivOrAffine.meet (.inl rfl) A.aff s)
  have ex : ∀ r, IsCechExactAt (sheaf A.L A.kill) univ (Option.elim' X A.U) r := fun r =>
    ex_univ A.kill_mem A.kill_one (Option.forall.2 ⟨aff, A.aff⟩) (cover_option ZX)
  have sn : sheaf A.L A.kill ≤ nat A.L := fun _ => inf_le_left
  refine exists_linear_equivariant A.free (pushRep.comp ρ) A.fracs (fun γ _ => fracs_push A γ)
    (presheaf (A := A) sheaf_anti (fun _ => sheaf_univ A.kill_one) fun γ _ _ => sheaf_smul γ)
    (presheaf (A := A) null_anti (fun _ h => funext fun z => h z trivial) fun γ s _ h z hz => h _ (meet_smul (X := univ) γ s hz))
    le (d_ne o) (fun r hr => ex_iff.1 fun c hc => ?_) (Rep o A) (fun α m α' m' c c' k h h' => ?_) (fun α m => ?_)
    (fun γ _ _ _ h => h.smul γ) fun α m c c' h => ?_
  · rcases eq_or_ne r 0 with rfl | r0
    · refine bd_congr (zero_mem _) fun s l z _ => congrFun (sheaf_univ (L := A.L) A.kill_one ?_) z
      simpa [List.length_eq_zero_iff.1 l] using hc.1 s l
    obtain ⟨s, -, eZ⟩ := A.Z_eq
    exact mayer_inj sheaf_anti r0 (subset_univ X) (ex r) hc (ex_sheaf A.kill_mem aff A.aff s
      (fun z _ => (em' (z ∈ A.Z)).imp (mem_cover A).2 fun h => eZ.le h) (.inr (by simpa [← Fintype.card_congr o] using hr))
      (cechCocycles_anti sheaf_anti (subset_univ X) hc))
  · obtain ⟨n, ⟨F, p⟩, F', p'⟩ := ((pres α m).and (pres α' m')).exists
    exact ⟨add_mem (Submodule.smul_mem _ k h.1) h'.1, _, _, _, p.add p' k, sym_lin p p' (h.sym m p) (h'.sym m' p') k⟩
  · obtain ⟨n, F, p⟩ := (pres α m).exists
    have rn : ∀ i, IsReg A.L X (a i ^ n.factorial) := fun i => (Variety.regAlg aff).pow_mem (reg i) _
    have au : IsUnivOrAffine A.L X := .inr aff
    obtain ⟨e, e1, -, e2⟩ := exists_proj (α := α) A.kill_mem (lat A).fg au.stable (nat_quasi au p.mem) fun ν hν => by
      obtain ⟨r, hr⟩ := fracs_kill A m ν hν
      exact eventually_atTop.2 ⟨r, fun k hk z _ => congrFun (Module.End.pow_map_zero_of_le hk hr) z⟩
    replace p := pres_act (stable_Z A) aff rn p e
    rw [e2] at p
    obtain ⟨t, ht, rt⟩ := exists_t' p ⟨A.L, le_rfl, rfl⟩ aff rn
    have hb := ht.mul_coeff_mem_cechCocycles p.mem
    obtain ⟨c, hc, k⟩ := mayer_surj (b := fun s => act ℂ e F * cf t s) sheaf_anti (subset_univ X) (ex (d + 1)) ⟨fun s l => ⟨hb.1 s l, by
      have st := (au.meet A.aff s).stable
      have : cf t s ∈ Variety.regAlg (aff_meet aff A.aff s) := cauchyFantappie_mem fun i hi j => (rt i j).subset (sub_meet (by simpa))
      exact nil_mul A.kill_mem st (nil_anti inter_subset_left e1) fun z hz b hb => IsReg.periodic this hb hz (st z hz b hb)⟩, hb.2⟩
    exact ⟨c, hc, _, _, _, p, (ht.sym_iff p.mem).2 (bd_mono sn k)⟩
  · obtain ⟨n, F, p⟩ := (pres α m).exists
    obtain ⟨t, ht⟩ := exists_t p
    have x := (ht.sym_iff p.mem).1 (h.sym m p)
    trans c - c' ∈ bd (sheaf A.L A.kill) univ A.U d
    · refine ⟨fun h' => ?_, fun k => ⟨(Submodule.sub_mem_iff_right _ h.1).1 (cechBoundaries_le_cechCocycles sheaf_anti le k), _, _, _, p, ?_⟩⟩
      · have hc := sub_mem h.1 h'.1
        refine mayer_inj sheaf_anti (d_ne o) (subset_univ X) (ex d) hc
          (bd_sheaf A.kill_mem (lat A) (.inr aff) A.aff (cechCocycles_anti sheaf_anti (subset_univ X) hc) ?_)
        simpa using sub_mem x ((ht.sym_iff p.mem).1 (h'.sym m p))
      · rw [ht.sym_iff p.mem]
        simpa using sub_mem x (bd_anti nat_anti (subset_univ X) (bd_mono sn k))
    · exact exists_congr fun e => and_congr_right' (forall₄_congr fun _ _ _ _ => sub_eq_zero.symm)

end ArtinSoluble.Z.K.AlgClass
