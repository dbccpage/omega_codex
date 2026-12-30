import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh Topology
open ArtinSoluble.Z.K (cob cob_cons)
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {m k : ℕ}

section
variable {V W : Rep.{0} R G}

theorem std_eqv (ψ : V ⟶ (std k).obj W) (g v) (s : List G) : (ψ.hom (V.ρ g v)).1 (s.map (g * ·)) = W.ρ g ((ψ.hom v).1 s) := by
  rw [Rep.hom_comm_apply]; exact (stdRho_apply W k g _ _).trans (by simp)

theorem isSm_std_obj (V : Rep.{0} R G) (k) : IsSmoothRep ((std k).obj V) := fun c => (IsStd.sm c.2).mono fun g e =>
  Subtype.ext <| funext fun s => (e (s.map (g⁻¹ * ·))).symm.trans (by simp)

theorem exists_cochain (sm : IsSmoothRep V) (c : List G → V →ₗ[R] W) (lc : ∀ v, ArtinAllFields.Cx.StandardResolution₂.LC (c · v))
    (eqv : ∀ g v (s : List G), c (s.map (g * ·)) (V.ρ g v) = W.ρ g (c s v)) (k : ℕ) :
    ∃ ψ : V ⟶ (std k).obj W, ∀ v s, (ψ.hom v).1 s = if s.length = k then c s v else 0 := by
  obtain ⟨L, e⟩ : ∃ L : V →ₗ[R] List G → W, ∀ v s, L v s = if s.length = k then c s v else 0 :=
    ⟨.pi fun s => if s.length = k then c s else 0, fun v s => by rw [LinearMap.pi_apply]; split_ifs <;> rfl⟩
  have q : ∀ g v (s : List G), L (V.ρ g v) (s.map (g * ·)) = W.ρ g (L v s) := fun g v s => by by_cases l : s.length = k <;> simp [e, l, eqv]
  have mem : ∀ v, IsStd W k (L v) := fun v => ⟨fun s l => by rw [e, if_neg l],
    fun Y _ l => by simp only [e, List.length_map]; exact (lc v Y l).comp fun w => if l.length = k then w else 0, (sm v).mono fun g h s => by rw [← q, h]⟩
  exact ⟨Rep.ofHom (ρ := V.ρ) (σ := stdRho W k) ⟨L.codRestrict _ mem, fun g => LinearMap.ext fun v => Subtype.ext <| funext fun s =>
    Eq.trans (congrArg (L (V.ρ g v)) (by simp)) (q g v (s.map (g⁻¹ * ·)))⟩, e⟩

theorem cob_length {I M : Type} [AddCommGroup M] (c : List I → M) (s : List I) :
    cob (fun t => if t.length = k then c t else 0) s = if s.length = k + 1 then cob c s else 0 := by
  split_ifs
  · exact ArtinSoluble.Z.K.cob_congr fun t _ _ => if_pos (by omega)
  · exact (ArtinSoluble.Z.K.cob_congr fun t _ _ => if_neg (by omega)).trans ArtinSoluble.Z.K.cob_zero

theorem exists_const (sm : IsSmoothRep V) : ∃ ψ : V ⟶ (std 0).obj V, ∀ v s, (ψ.hom v).1 s = if s.length = 0 then v else 0 :=
  exists_cochain sm (fun _ => .id) (fun v _ _ _ => .const v) (fun _ _ _ => rfl) 0

theorem exists_cup_aux (ψ : V ⟶ (std (m + 1)).obj W) (cl : ψ ≫ (dS _).app W = 0) : ∃ u : ∀ k, (std (k + 1)).obj V ⟶ (std (m + k + 1)).obj W,
    (∀ k c s, ((u k).hom c).1 s = if s.length = m + k + 1 then (ψ.hom (c.1 (s.take (s.length - m)))).1 (s.drop (s.length - (m + 1))) else 0) ∧
    (dS 0).app V ≫ u 0 = evS.app V ≫ ψ ∧ ∀ k, (dS (k + 1)).app V ≫ u (k + 1) = u k ≫ (dS _).app W := by
  have : ∀ k, ∃ u : (std (k + 1)).obj V ⟶ (std (m + k + 1)).obj W, ∀ c s,
      (u.hom c).1 s = if s.length = m + k + 1 then (ψ.hom (c.1 (s.take (s.length - m)))).1 (s.drop (s.length - (m + 1))) else 0 := fun k => by
    obtain ⟨L, e⟩ : ∃ L : List G → stdSub V (k + 1) →ₗ[R] W, ∀ s c, L s c = (ψ.hom (c.1 (s.take (s.length - m)))).1 (s.drop (s.length - (m + 1))) :=
      ⟨fun s => .proj (s.drop (s.length - (m + 1))) ∘ₗ (stdSub W _).subtype ∘ₗ ψ.hom.toLinearMap ∘ₗ .proj (s.take (s.length - m)) ∘ₗ (stdSub V _).subtype,
        fun _ _ => rfl⟩
    simp only [← e]
    refine exists_cochain (isSm_std_obj V _) L (fun c Y _ l => ?_) (fun g c s => ?_) _ <;> simp only [e, List.length_map, ← List.map_take, ← List.map_drop]
    · refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ => ?_
      filter_upwards [(IsStd.lc c.2 Y (l.take (l.length - m))).eventually_eq y₀,
        (IsStd.lc (ψ.hom (c.1 ((l.take (l.length - m)).map (· y₀)))).2 Y (l.drop (l.length - (m + 1)))).eventually_eq y₀] with y a b
      rw [a, b]
    · rw [← std_eqv]; exact congrArg (fun v => (ψ.hom v).1 _) (std_eqv (𝟙 ((std (k + 1)).obj V)) g c _)
  choose u e using this
  refine ⟨u, e, std_ext fun c s => (e 0 (((dS 0).app V).hom c) s).trans ?_, fun k => std_ext fun c s => (e (k + 1) (((dS _).app V).hom c) s).trans ?_⟩
  · show _ = (ψ.hom (c.1 [])).1 s
    split_ifs with l
    · obtain ⟨g, t, rfl⟩ := List.exists_cons_of_length_eq_add_one l
      rw [l, standardDifferential_apply]; simp [cob_cons]
    · exact (IsStd.len (ψ.hom _).2 s l).symm
  · show _ = cob ((u k).hom c).1 s
    have z : ∀ v s, cob (fun t => (ψ.hom v).1 t) s = 0 := fun v s => congr(($(cl).hom v).1 s)
    rw [funext (e k c), cob_length, Ch.CapAux.leibniz m (fun t u => (ψ.hom (c.1 t)).1 u) fun u => by rw [IsStd.len c.2 [] (by simp), map_zero]; rfl,
      z, smul_zero, sub_zero]
    exact if_congr .rfl (lin_cob (LinearMap.proj (φ := fun _ => W) (s.drop (s.length - (m + 1))) ∘ₗ (stdSub W _).subtype ∘ₗ ψ.hom.toLinearMap) c.1 _) rfl
end

variable {V W : RepCochainComplex R G}

theorem exists_cup (ψ : V ⟶ standardResolutionTerm W (m + 1)) (cl : ψ ≫ dC W _ = 0) : ∃ u : ∀ k, standardResolutionTerm V (k + 1) ⟶ standardResolutionTerm W (m + k + 1),
    dC V 0 ≫ u 0 = evC V ≫ ψ ∧ ∀ k, dC V (k + 1) ≫ u (k + 1) = u k ≫ dC W _ := by
  choose u e a b using fun i => exists_cup_aux (W := W.X i) (ψ.f i) congr($(cl).f i)
  refine ⟨fun k => ⟨(u · k), fun i j _ => std_ext (V := W.X j) (W := (std _).obj (V.X i)) fun c s => ?_⟩, HomologicalComplex.hom_ext _ _ a,
    fun k => HomologicalComplex.hom_ext _ _ (b · k)⟩
  refine (congrArg (W.d i j).hom (e i k c s)).trans (Eq.trans ?_ (e j k (stdMap _ (V.d i j) c) s).symm)
  split_ifs
  · exact congrArg (fun f : V.X i ⟶ (std _).obj (W.X j) => (f.hom (c.1 (s.take (s.length - m)))).1 (s.drop (s.length - (m + 1)))) (ψ.comm i j)
  · exact map_zero _

theorem exists_aug (sm : ∀ a, IsSmoothRep (V.X a)) : ∃ u : V ⟶ standardResolutionTerm V 0, u ≫ evC V = 𝟙 V := by
  choose u e using fun a => exists_const (sm a)
  refine ⟨⟨u, fun i j _ => std_ext (V := V.X j) fun c s => ?_⟩, by ext i v; exact e i v []⟩
  refine (congrArg (V.d i j).hom (e i c s)).trans (Eq.trans ?_ (e j ((V.d i j).hom c) s).symm)
  split_ifs <;> simp
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
