import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.RankOneMeasure
open Ch Kron
variable {k G Y R A I : Type} [Field k] [Group G] [AddCommGroup R] [Module k R] [AddCommGroup A] [Module k A]

theorem acyclic_of_killed (comm : ∀ a b : G, a * b = b * a) (Φ : Sys k G I A) (v : Φ.Valid) {B : Set A} {Z : Submodule k A}
    (sub : ∀ s, Φ.sub s = .span k B) (null : ∀ s, Φ.null s = Z) (h : ∀ a ∈ B, ∃ T : Finset G, (T.card : k) = 1 ∧ ∑ g ∈ T, Φ.ρ g a = 0)
    (x : Φ.Ch) (cl : d x = 0) : ∃ y, d y = x := by
  let _ : CommGroup G := ⟨comm⟩
  have ms (g s t a) (m : a ∈ Φ.sub s) : Φ.ρ g a ∈ Φ.sub t := by simpa only [sub] using v.sub_act g s a m
  have mn (g s t a) (m : a ∈ Φ.null s) : Φ.ρ g a ∈ Φ.null t := by simpa only [null] using v.null_act g s a m
  have m (g g' : G) : Φ.IsMap Φ id (Φ.act g') (Φ.ρ g) :=
    ⟨by simp [← v.act_mul, comm], fun _ _ => ⟨fun a _ b _ => (v.lin g).1 a b, fun r a _ => (v.lin g).2 r a⟩, by simp [← v.ρ_mul, comm],
      fun _ _ => ms _ _ _, fun _ _ _ _ => mn _ _ _ _⟩
  have mo (g s a) (ha : a ∈ Φ.sub s) : Φ.map Φ (Φ.act 1) (Φ.ρ g) (Φ.of s a) = Φ.of s (Φ.ρ g a) := by
    rw [(m g 1).map_of ha, List.map_id'' v.act_one]
  let τ : Representation k G Φ.Ch :=
    { toFun g := Φ.map Φ (Φ.act 1) (Φ.ρ g)
      map_one' := Sys.hom_ext fun s _ a ha => by simp [mo _ _ _ ha, v.ρ_one]
      map_mul' g g' := Sys.hom_ext fun s _ a ha => by simp [mo _ _ _ ha, mo _ _ _ (ms _ s s a ha), v.ρ_mul] }
  have ht (g) (x : Φ.Ch) (cl : d x = 0) : ∃ y, τ g x = x + d y := by
    obtain ⟨H, -, e⟩ := (m g 1).prism (m g g) v v fun _ _ _ ha => ⟨ms _ _ _ _ ha, mn _ _ _ _⟩
    have : Φ.map Φ (Φ.act g) (Φ.ρ g) = .id := Sys.hom_ext fun s _ a ha => ((m g g).map_of ha).trans (Φ.isCo_of.inv g s a ha (ms _ _ _ _ ha))
    exact ⟨H x, sub_eq_iff_eq_add'.1 (by simpa [this, cl, τ] using e x)⟩
  let N : Submodule k Φ.Ch :=
    { carrier := {x | ∃ e, τ.asAlgebraHom e x = 0 ∧ ∀ x, d x = 0 → ∃ y, τ.asAlgebraHom e x = x + d y}
      zero_mem' := ⟨1, by simp, fun _ _ => ⟨0, by simp⟩⟩
      smul_mem' := fun r x ⟨e, a, b⟩ => ⟨e, by simp [a], b⟩
      add_mem' := by
        rintro x x' ⟨e, a, b⟩ ⟨e', a', b'⟩
        refine ⟨e * e', ?_, fun x cl => ?_⟩
        · rw [map_add]; nth_rw 1 [mul_comm]; simp [a, a']
        · obtain ⟨y, hy⟩ := b' x cl
          obtain ⟨z, hz⟩ := b (x + d y) (by simp [cl, v.isDifferentialGraded₂.dd])
          exact ⟨y + z, by rw [map_mul, Module.End.mul_apply, hy, hz, map_add, add_assoc]⟩ }
  have all (x) : x ∈ N := by
    induction x using Sys.Ch.ind with
    | add _ _ a b => exact add_mem a b
    | of s a ha =>
      rw [sub] at ha
      induction ha using Submodule.span_induction with
      | zero => simp
      | add a b ha hb x y => rw [(Φ.isCo_of.lin s).add a (sub s ▸ ha) b (sub s ▸ hb)]; exact add_mem x y
      | smul r a ha x => rw [(Φ.isCo_of.lin s).smul r a (sub s ▸ ha)]; exact N.smul_mem r x
      | mem a ha =>
        obtain ⟨T, c, z⟩ := h a ha
        have ha := (sub s).ge (Submodule.subset_span ha)
        refine ⟨∑ g ∈ T, .single g 1, ?_, fun x cl => ?_⟩
        · have : ∑ g ∈ T, (⟨Φ.ρ g a, ms _ _ _ _ ha⟩ : Φ.sub s) = 0 := Subtype.ext (by simpa using z)
          have := congrArg (Φ.isCo_of.lin s).lm this
          rw [map_sum, map_zero] at this
          simpa [τ, mo _ _ _ ha, LinOn.lm] using this
        · choose y e using (ht · x cl)
          exact ⟨∑ g ∈ T, y g, by simp [e, Finset.sum_add_distrib, ← Nat.cast_smul_eq_nsmul k, c]⟩
  obtain ⟨e, a, b⟩ := all x
  obtain ⟨y, e⟩ := b x cl
  exact ⟨-y, by rw [map_neg]; exact neg_eq_of_add_eq_zero_left (e.symm.trans a)⟩

variable [MulAction G Y] [TopologicalSpace Y] [ContinuousConstSMul G Y] (k) (Δ : Subgroup G)

structure IsThin (U : Set Y) : Prop where
  test : IsTest .univ U
  avg : ∃ T : Finset Δ, (T.card : k) = 1 ∧ ∀ y, ∑ t ∈ T, (if t.1⁻¹ • y ∈ U then (1 : k) else 0) = 0

theorem test_smul {U : Set Y} (h : IsTest .univ U) (g : G) : IsTest .univ (g • U) := ⟨h.compact.smul g, h.isOpen.smul g, Set.subset_univ _⟩

variable [Δ.Normal] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem exists_primitive (comm : ∀ a b : Δ, a * b = b * a) (O : Set Y) (st : ∀ g : G, ∀ y ∈ O, g • y ∈ O) {n : ℕ} (c : List G → Set Y → R)
    (dist : ∀ s, IsDist .univ (c s)) (deg : ∀ s U, s.length ≠ n + 2 → c s U = 0) (supp : ∀ s U, IsTest O U → c s U = 0)
    (inv : ∀ g s U, IsTest .univ U → c (List.map (g * ·) s) (g • U) = c s U) (closed : ∀ s U, IsTest .univ U → cob (c · U) s = 0) :
    ∃ b : List G → Set Y → R, (∀ s, IsDist .univ (b s)) ∧ (∀ U, b [] U = 0) ∧ ∀ U, IsThin k Δ U → ∀ s,
      (U ⊆ O → b s U = 0) ∧ (∀ g, b (s.map (g * ·)) (g • U) = b s U) ∧ c s U = cob (b · U) s := by
  let i (U : Set Y) : Y → k := U.indicator 1
  let ρ (g : G) : (Y → k) →ₗ[k] Y → k := .funLeft k k (g⁻¹ • ·)
  have ρi (g U) : ρ g (i U) = i (g • U) := by ext y; simp [ρ, i, Set.indicator_apply, Set.mem_smul_set_iff_inv_smul_mem]
  have sp {𝓤 : Set (Set Y)} (g) (h : ∀ U ∈ 𝓤, g • U ∈ 𝓤) : .span k (i '' 𝓤) ≤ (Submodule.span k (i '' 𝓤)).comap (ρ g) :=
    Submodule.span_le.2 (Set.image_subset_iff.2 fun U m => Submodule.subset_span ⟨_, h U m, (ρi g U).symm⟩)
  have eq {𝓤 : Set (Set Y)} (F F' : (Y → k) →ₗ[k] R) (h : ∀ U ∈ 𝓤, F (i U) = F' (i U)) : ∀ a ∈ Submodule.span k (i '' 𝓤), F a = F' a :=
    LinearMap.eqOn_span (Set.forall_mem_image.2 h)
  let Φ : Sys k G G (Y → k) := ⟨(· * ·), fun g => ρ g, fun _ => .span k (i '' {U | IsThin k Δ U}), fun _ => .span k (i '' {U | IsTest O U})⟩
  have v : Φ.Valid := by
    refine ⟨one_mul, mul_assoc, by simp [Φ], fun g => (ρ g).isLinear, fun a => funext (by simp [Φ, ρ]), fun _ _ _ => funext (by simp [Φ, ρ, mul_smul]),
      fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun g _ => sp g ?_, fun g _ => sp g fun U h => ?_⟩
    · rintro U ⟨t, T, a, b⟩
      refine ⟨test_smul t g, T.map (MulAut.conjNormal g).toEquiv.toEmbedding, by simpa, fun y => ?_⟩
      rw [Finset.sum_map]
      refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (b (g⁻¹ • y))
      simp [Set.mem_smul_set_iff_inv_smul_mem, mul_smul]
    · exact (test_smul (IsTest.univ h) g).of_sub (Set.smul_set_subset_iff.2 fun y m => st g y (h.sub m))
  have ex (s) : ∃ F : (Y → k) →ₗ[k] R, ∀ U, IsTest .univ U → F (i U) = c s U := by
    obtain ⟨F, e⟩ := (dist s).exists_linear (R := k)
    obtain ⟨F, rfl⟩ := F.exists_extend
    exact ⟨F, e⟩
  choose F hF using ex
  have F1 (g s) : ∀ a ∈ Φ.sub s, F (s.map (g * ·)) (ρ g a) = F s a := eq (F _ ∘ₗ ρ g) _ fun U h => by
    rw [LinearMap.comp_apply, ρi, hF _ _ (test_smul h.test g), hF _ _ h.test, inv _ _ _ h.test]
  have F2 (s) : ∀ a ∈ Φ.null s, F s a = 0 := eq _ 0 fun U h => (hF _ _ (IsTest.univ h)).trans (supp _ _ h)
  have F3 (s : List G) (l : s.length ≠ n + 2) : ∀ a ∈ Φ.sub s, F s a = 0 := eq _ 0 fun U h => (hF _ _ h.test).trans (deg _ _ l)
  have ca (s a) : cob F s a = cob (F · a) s := ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ a) F s
  have F4 (s) : ∀ a ∈ Φ.sub s, cob (F · a) s = 0 := fun a m => (ca s a).symm.trans <|
    eq _ 0 (fun U h => by simp only [ca, hF _ _ h.test]; exact closed _ _ h.test) a m
  have lin (s) : LinOn (Φ.sub s) (F s) := ⟨by simp, by simp⟩
  have v' := v.res Δ.subtype Δ.subtype_injective
  have ac := acyclic_of_killed comm _ v' (fun _ => rfl) (fun _ => rfl) (B := i '' {U | IsThin k Δ U}) (Z := Φ.null []) (by
    rintro _ ⟨U, ⟨-, T, a, b⟩, rfl⟩
    exact ⟨T, a, funext fun y => (Finset.sum_apply _ _ _).trans (b y)⟩)
  have co : (Φ.res Δ.subtype).IsCo fun s a => if s.length = n + 2 then F s a else 0 :=
    ⟨by simp, fun s => by split_ifs; exacts [lin s, ⟨by simp, by simp⟩], fun s a _ m => by simp [F2 s a m],
      fun g s a m _ => if_congr (by simp) (F1 g s a m) rfl⟩
  obtain ⟨b, hb, e⟩ := Sys.IsCocycle.rigid (Φ := Φ) (σ := .trivial k G R) (S := ⊤) (g := n) (c := fun s => F s) (by simp)
    ⟨⟨fun _ _ => rfl, fun s _ => lin s, fun g s _ => F1 g s, by simp, fun _ t _ _ a _ => F2 t a⟩, fun _ t _ _ => F4 t⟩ v
    (fun _ _ => inferInstance) Δ (by simp) (fun _ _ x _ => ac x) fun x cl => by
      obtain ⟨y, rfl⟩ := ac x cl
      clear cl
      induction y using Sys.Ch.ind with
      | add x y a b => rw [map_add, map_add, a, b, add_zero]
      | of s a m =>
        rw [co.desc_d v' m]
        exact (ArtinSoluble.Z.K.cob_congr fun t _ _ => ite_eq_left_iff.2 fun l => (F3 t l a m).symm).trans (F4 s a m)
  have ex (s : List G) : ∃ B : (Y → k) →ₗ[k] R, (s.length ≠ n + 1 → B = 0) ∧ (s.length = n + 1 → ∀ a ∈ Φ.sub s, B a = b s a) := by
    by_cases l : s.length = n + 1
    · obtain ⟨B, e⟩ := (hb.lin s l).lm.exists_extend
      exact ⟨B, by simp [l], fun _ a m => LinearMap.congr_fun e ⟨a, m⟩⟩
    · exact ⟨0, by simp [l]⟩
  choose B B0 B1 using ex
  refine ⟨fun s U => B s (i U), fun s => (isDist_indicator (1 : k)).map (B s).toAddMonoidHom, by simp [B0], fun U h s => ?_⟩
  have m : i U ∈ Φ.sub s := Submodule.subset_span ⟨U, h, rfl⟩
  rw [← and_assoc]
  constructor
  · by_cases l : s.length = n + 1
    · refine ⟨fun o => (B1 s l _ m).trans (hb.null s s (List.Subset.refl _) l _ m (Submodule.subset_span ⟨U, h.test.of_sub o, rfl⟩)), fun g => ?_⟩
      dsimp only
      rw [← ρi, B1 s l _ m, B1 _ (by simpa) _ (v.sub_act g s _ m)]
      exact hb.eqv g s l _ m
    · simp [B0, l]
  · by_cases l : s.length = n + 2
    · rw [← hF _ _ h.test, e s l _ m]
      exact ArtinSoluble.Z.K.cob_congr fun t _ _ => (B1 t (by omega) _ m).symm
    · rw [deg _ _ l, ArtinSoluble.Z.K.cob_congr (c' := fun _ => 0) fun t _ _ => by simp [B0 t (by omega)], ArtinSoluble.Z.K.cob_zero]

end ArtinAllFields.Zeta.RankOneMeasure
