import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AcyclicCarriers.Acyclicity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AcyclicCarriers.Homotopy
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op
open Z.K (cob)
variable {p : ℕ} [Fact p.Prime] {k J I Γ A : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Nonempty J]
  [Group Γ] [MulAction Γ I] [AddCommGroup A] [DistribMulAction Γ A]

structure IsRelCochain (𝔠 : Cut p) (ρ : Γ →* GL J k) (U : I → Submodule k (J → k)) (X : Set I) (f : List I → ((J → k) → ℤ) → A) : Prop where
  add : ∀ t φ ψ, Good 𝔠 (subs U t) φ → Good 𝔠 (subs U t) ψ → f t (φ + ψ) = f t φ + f t ψ
  smul : ∀ (γ : Γ) t φ, Good 𝔠 (subs U (t.map (γ • ·))) φ → f (t.map (γ • ·)) φ = γ • f t (φ ∘ (ρ γ).val.mulVec)
  rel : ∀ t φ, Good 𝔠 (subs U t) φ → sInf (subs U t) ≠ ⊥ ∨ (∀ i ∈ t, i ∈ X) → f t φ = 0

theorem IsRelCochain.exact {𝔠 : Cut p} {ρ : Γ →* GL J k} {U : I → Submodule k (J → k)} {X : Set I} {f : List I → ((J → k) → ℤ) → A}
    (h : IsRelCochain 𝔠 ρ U X f) (closed : ∀ t φ, Good 𝔠 (subs U t) φ → cob (f · φ) t = 0)
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (hU : ∀ γ i, U (γ • i) = (U i).map (ρ γ).val.mulVecLin)
    (stable : ∀ γ : Γ, ∀ i ∈ X, γ • i ∈ X) (all : ∀ χ : (J → k) →ₗ[k] k, χ ≠ 0 → ∃ i ∈ X, U i = LinearMap.ker χ)
    (hA : Function.Bijective fun a : A => 𝔠.c • a) :
    ∃ g, IsRelCochain 𝔠 ρ U X g ∧ ∀ t φ, Good 𝔠 (subs U t) φ → f t φ = cob (g · φ) t := by
  classical
  let M := (J → k) → ℤ
  let N := (List I →₀ (J → k) → ℚ) × A
  let q : M →+ (J → k) → ℚ := (Int.castAddHom ℚ).compLeft _
  let sg : List I → M → N := fun t φ => (.single t (q φ), f t φ)
  let d : N →+ N := AcyclicCarriers.bd.prodMap 0
  let Gr := fun P : Submodule k (J → k) → Prop => AddSubgroup.closure {x | ∃ t φ, Good 𝔠 (subs U t) φ ∧ P (sInf (subs U t)) ∧ sg t φ = x}
  let Z : AddSubgroup N := (AcyclicCarriers.inX X).prod ⊥
  have gen : ∀ {P : Submodule k (J → k) → Prop} {t φ}, Good 𝔠 (subs U t) φ → P (sInf (subs U t)) → sg t φ ∈ Gr P := fun a b => AddSubgroup.subset_closure ⟨_, _, a, b, rfl⟩
  have ind : ∀ {P x} (F : N →+ N) {S : AddSubgroup N}, x ∈ Gr P → (∀ t φ, Good 𝔠 (subs U t) φ → P (sInf (subs U t)) → F (sg t φ) ∈ S) → F x ∈ S := fun F S m k =>
    (AddSubgroup.closure_le (S.comap F)).2 (by rintro _ ⟨t, φ, a, b, rfl⟩; exact k t φ a b) m
  clear_value Gr
  have mono : ∀ {P P' : Submodule k (J → k) → Prop}, (∀ W, P W → P' W) → Gr P ≤ Gr P' := fun l _ m => ind (.id N) m fun _ _ a b => gen a (l _ b)
  have dsg : ∀ t φ, Good 𝔠 (subs U t) φ → d (sg t φ) = cob (sg · φ) t := fun t φ g =>
    Prod.ext (AcyclicCarriers.bd_single.trans (ArtinSoluble.Z.K.map_cob (AddMonoidHom.fst _ A) (sg · φ) t).symm) ((ArtinSoluble.Z.K.map_cob (AddMonoidHom.snd _ A) (sg · φ) t).trans (closed t φ g)).symm
  let Sg : ∀ P, AcyclicCarriers.Ch 𝔠 U ∅ P →+ N := fun P => .mk' (fun z => (AcyclicCarriers.mr q z.1, z.1.sum f)) fun a b => Prod.ext (map_add (AcyclicCarriers.mr q) _ _) (by
    have f0 : ∀ t ∈ a.1.support ∪ b.1.support, f t 0 = 0 := fun t _ => by simpa using h.add t 0 0 .zero .zero
    change (a.1 + b.1).sum f = a.1.sum f + b.1.sum f
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_add f f0, Finsupp.sum_of_support_subset _ Finset.subset_union_left f f0,
      Finsupp.sum_of_support_subset _ Finset.subset_union_right f f0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => h.add t _ _ (a.2 t).1.1 (b.2 t).1.1)
  have rep : ∀ P, Gr P ≤ (Sg P).range := fun P x m => ind (.id N) m fun t φ a b =>
    ⟨⟨_, AcyclicCarriers.single_mem (t := t) ⟨a, by simp⟩ b⟩, Prod.ext (AcyclicCarriers.mapRange_chain_single q) (Finsupp.sum_single_index (by simpa using h.add t 0 0 .zero .zero))⟩
  have mem : ∀ P z, Sg P z ∈ Gr P := fun P z => by
    have : Sg P z = z.1.sum sg := Prod.ext ((congrArg (AcyclicCarriers.mr q) z.1.sum_single).symm.trans (by rw [Finsupp.sum, Finsupp.sum, Prod.fst_sum]; simp [sg]))
      (by rw [Finsupp.sum, Prod.snd_sum]; rfl)
    rw [this]; exact sum_mem fun t m => gen (z.2 t).1.1 ((z.2 t).2 (Finsupp.mem_support_iff.1 m))
  have qX : ∀ z, AcyclicCarriers.mr q z ∈ AcyclicCarriers.inX X → z ∈ AcyclicCarriers.inX X := fun z m t => ⟨trivial, fun n => (m t).2 fun e => n (funext fun v => (Int.cast_eq_zero (α := ℚ)).1 (congrFun e v))⟩
  have c0 : 𝔠.c ≠ 0 := fun e => 𝔠.coprime ((dvd_zero p).trans (e ▸ 𝔠.dvd))
  have bA : ∀ n, Function.Bijective fun a : A => 𝔠.c ^ n • a := fun n : ℕ => by simpa using hA.iterate n
  have ex : ∀ P, Monotone P → ∀ x ∈ away 𝔠.c (Gr P), d x ∈ Z → ∃ y ∈ away 𝔠.c (Gr P), x - d y ∈ Z := by
    rintro P mo x ⟨n, m⟩ c
    obtain ⟨z, e⟩ := rep P m
    obtain ⟨r, b⟩ := AcyclicCarriers.acyclic all mo z.2 (qX _ (by have := nsmul_mem c (𝔠.c ^ n); rw [← map_nsmul, ← e] at this; rw [← AcyclicCarriers.boundary_chainMapRange]; exact this.1))
    obtain ⟨_, ⟨y, hy, rfl⟩, u, hu, eu⟩ := AddSubgroup.mem_sup.1 b
    obtain ⟨v, ev⟩ := rep P (sub_mem (nsmul_mem (mem P z) (𝔠.c ^ r)) (ind d (mem P ⟨y, hy⟩) fun t φ a b => by
      rw [dsg t φ a]; exact ArtinSoluble.Z.K.cob_mem fun _ s _ => gen (a.mono le_rfl (AcyclicCarriers.subs_mono s)) (mo (sInf_le_sInf (AcyclicCarriers.subs_mono s)) b)))
    have v1 : (Sg P v).1 ∈ AcyclicCarriers.inX X := by
      rw [ev]; change 𝔠.c ^ r • AcyclicCarriers.mr q z.1 - AcyclicCarriers.bd (AcyclicCarriers.mr q y) ∈ _
      rw [AcyclicCarriers.boundary_chainMapRange, ← map_nsmul, ← map_sub, ← eu, add_sub_cancel_left]; exact AcyclicCarriers.mapRange_mem_inX q hu
    have v2 : (Sg P v).2 = 0 := Finset.sum_eq_zero fun t m => h.rel t _ (v.2 t).1.1 (.inr ((qX _ v1 t).2 (Finsupp.mem_support_iff.1 m)))
    obtain ⟨w, ew⟩ : ∃ w : N, 𝔠.c ^ (r + n) • w = Sg P ⟨y, hy⟩ := Function.Surjective.prodMap (f := (𝔠.c ^ (r + n) • ·))
      (fun z => ⟨((𝔠.c ^ (r + n) : ℕ) : ℚ)⁻¹ • z, by beta_reduce; rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simp [c0])]⟩) (bA (r + n)).2 (Sg P ⟨y, hy⟩)
    rw [e, ← ew, smul_smul, ← pow_add, map_nsmul, ← nsmul_sub] at ev
    rw [ev] at v1 v2
    exact ⟨w, ⟨r + n, ew ▸ mem P _⟩, fun t => ⟨trivial, fun ne => (v1 t).2 (mt (nsmul_eq_zero_iff_right (pow_ne_zero _ c0)).1 ne)⟩, (bA (r + n)).1 (v2.trans (nsmul_zero _).symm)⟩
  obtain ⟨b, hb⟩ : ∃ b : Γ → (List I →₀ (J → k) → ℚ) →+ List I →₀ (J → k) → ℚ, ∀ γ t φ, b γ (.single t φ) = .single (t.map (γ • ·)) (φ ∘ (ρ γ⁻¹).val.mulVec) :=
    ⟨fun γ => (AcyclicCarriers.md (.map (γ • ·))).comp (AcyclicCarriers.mr (.mk' (· ∘ (ρ γ⁻¹).val.mulVec) fun _ _ => rfl)), by simp⟩
  have ρm : ∀ γ δ, (ρ γ).val.mulVec ∘ (ρ δ).val.mulVec = (ρ (γ * δ)).val.mulVec := fun _ _ => funext (by simp)
  have ρ1 : (ρ 1).val.mulVec = id := funext (by simp)
  let a : Γ → N →+ N := fun γ => (b γ).prodMap (DistribSMul.toAddMonoidHom A γ)
  let e := fun γ => (GeneralLinearGroup.toLin (ρ γ)).toLinearEquiv
  have su : ∀ (γ : Γ) t, subs U (t.map (γ • ·)) = Submodule.orderIsoMapComap (e γ) '' subs U t := fun γ t => by
    have : ∀ i, U (γ • i) = Submodule.orderIsoMapComap (e γ) (U i) := hU γ
    ext; simp only [subs, Set.image_image, ← this]; simp
  have gd : ∀ γ (t : List I) (φ : M), Good 𝔠 (subs U (t.map (γ • ·))) φ → Good 𝔠 (subs U t) (φ ∘ (ρ γ).val.mulVec) := fun γ t φ g =>
    (g.comp (e γ)).mono le_rfl fun W m => ⟨_, (su γ t).symm.subset ⟨W, m, rfl⟩, Submodule.comap_map_eq_of_injective (e γ).injective W⟩
  have dg : ∀ (γ : Γ) t, sInf (subs U (t.map (γ • ·))) ≠ ⊥ ↔ sInf (subs U t) ≠ ⊥ := fun γ t => by
    rw [su, ← map_sInf]; exact (map_eq_bot_iff _).not
  have asg : ∀ γ (t : List I) φ, Good 𝔠 (subs U (t.map (γ • ·))) φ → sg (t.map (γ • ·)) φ = a γ (sg t (φ ∘ (ρ γ).val.mulVec)) := fun γ t φ g =>
    Prod.ext (show Finsupp.single _ (q φ) = b γ (.single t (q φ ∘ (ρ γ).val.mulVec)) by rw [hb, Function.comp_assoc, ρm, mul_inv_cancel, ρ1]; rfl) (h.smul γ t φ g)
  have hom := AcyclicCarriers.homotopy (Γ := Γ) (G := fun t => AcyclicCarriers.good 𝔠 (subs U t)) (C := fun t => away 𝔠.c (Gr fun W => sInf (subs U t) ≠ ⊥ → W ≠ ⊥)) (Z := Z) (X := X) (sg := sg) (d := d)
  replace hom := hom (fun t => AcyclicCarriers.free_bounded (AcyclicCarriers.good 𝔠 (subs U t)) fun φ (g : Good 𝔠 (subs U t) φ) => g.tame.finite_range (NeZero.ne p))
  replace hom := hom fun t s l => by
    have sub := AcyclicCarriers.subs_mono (U := U) l
    have := @mono (fun W => sInf (subs U t) ≠ ⊥ → W ≠ ⊥) (fun W => sInf (subs U s) ≠ ⊥ → W ≠ ⊥) fun W a n => a (ne_bot_of_le_ne_bot n (sInf_le_sInf sub))
    exact ⟨fun φ (g : Good 𝔠 (subs U s) φ) => g.mono le_rfl sub, AcyclicCarriers.away_mono dvd_rfl this⟩
  replace hom := hom (fun t φ a ψ b => by simp only [sg]; rw [map_add, Finsupp.single_add, h.add t φ ψ a b]; rfl)
  replace hom := hom (fun t φ g => ⟨AcyclicCarriers.le_away (gen (P := fun W => sInf (subs U t) ≠ ⊥ → W ≠ ⊥) g id), dsg t φ g, fun x => ⟨AcyclicCarriers.single_mem (t := t) (φ := q φ) trivial x, h.rel t φ g (.inr x)⟩⟩)
  replace hom := hom (fun x => Prod.ext (AcyclicCarriers.bd_bd x.1) rfl)
  replace hom := hom (fun x m => ⟨AcyclicCarriers.boundary_mem_inX m.1, rfl⟩)
  replace hom := hom (fun t => ex (fun W => sInf (subs U t) ≠ ⊥ → W ≠ ⊥) fun _ _ l a n => ne_bot_of_le_ne_bot (a n) l)
  replace hom := hom (free)
  replace hom := hom (stable)
  replace hom := hom (a)
  replace hom := hom (fun γ => AddMonoidHom.mk' (fun φ : M => φ ∘ (ρ γ).val.mulVec) fun _ _ => rfl)
  replace hom := hom (fun γ δ ⟨z, x⟩ => Prod.ext (show b (γ * δ) z = b γ (b δ z) by
      induction z using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add _ _ x y => simp only [map_add, x, y]
      | single t φ => simp only [hb, List.map_map, Function.comp_assoc, ρm, _root_.mul_inv_rev, comp_smul_left]) (mul_smul γ δ x))
  replace hom := hom (fun γ δ φ => congrArg (φ ∘ ·) (ρm γ δ).symm)
  replace hom := hom (fun γ ⟨z, x⟩ => Prod.ext (show AcyclicCarriers.bd (b γ z) = b γ (AcyclicCarriers.bd z) by
      induction z using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add _ _ x y => simp only [map_add, x, y]
      | single t φ => simp only [hb, AcyclicCarriers.bd_single, ArtinSoluble.Z.K.map_cob, ArtinSoluble.Z.K.cob_map]) (smul_zero (A := A) γ).symm)
  replace hom := hom (fun γ x m => ⟨AcyclicCarriers.mem_of_singles (z := x.1) (b γ) (S := AcyclicCarriers.inX X) fun t n => by
      rw [hb]; exact AcyclicCarriers.single_mem trivial (List.forall_mem_map.2 fun i k => stable γ i ((m.1 t).2 n i k)), show γ • x.2 = 0 by rw [show x.2 = 0 from m.2, smul_zero]⟩)
  replace hom := hom (fun γ s x m => AcyclicCarriers.away_bind (a γ) m fun y m => ind (a γ) m fun t φ g k => by
      have g' := gd γ⁻¹ (t.map (γ • ·)) φ (by simpa [Function.comp_def] using g)
      have := asg γ t _ g'
      rw [Function.comp_assoc, ρm, inv_mul_cancel, ρ1, Function.comp_id] at this
      rw [← this]; exact AcyclicCarriers.le_away (gen g' fun n => (dg γ t).2 (k ((dg γ s).1 n))))
  obtain ⟨H, eq, ok⟩ := hom fun γ t φ g => ⟨gd γ t φ g, asg γ t φ g⟩
  refine ⟨fun t φ => (H t φ).2, ⟨fun t φ ψ a b => congrArg Prod.snd ((ok t φ a).add ψ b), fun γ t φ _ => congrArg Prod.snd (eq γ t φ), fun t φ g => ?_⟩, fun t φ g => ?_⟩
  · rintro (n | x)
    · obtain ⟨r, m⟩ := (ok t φ g).mem
      exact (bA r).1 ((ind (.id N) (S := (AddMonoidHom.snd (List I →₀ (J → k) → ℚ) A).ker) m fun t φ g k => h.rel t φ g (.inl (k n)) : _ = (0 : A)).trans (nsmul_zero _).symm)
    · exact congrArg Prod.snd ((ok t φ g).zero x)
  · have : f t φ - (cob (H · φ) t).2 - 0 = 0 := (ok t φ g).eq.2
    rw [sub_zero, sub_eq_zero] at this
    exact this.trans (ArtinSoluble.Z.K.map_cob (AddMonoidHom.snd _ A) _ _)

end ArtinSoluble.L.Op
