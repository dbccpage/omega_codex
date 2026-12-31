import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.NormalisedBasis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.DiscIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Liouville
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.CharacterAffinoid
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {R S : Type} {F : Frame K} {Φ : weil K}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  (hp : p ≠ 2) {I : IwasawaVolumeForm K} (B : Bd₀ F) (Δ : Kˣ →ₜ* (Circ.reg R)ˣ) {Δ' : Kˣ →ₜ* (Circ.reg S)ˣ} {f : R →+* S} {hf : Continuous f}
open Circ (reg regMap regConst)

def boundaryCircleDet : H Δ [⋀^Emb p K]→ₗ[reg R] Circ R := altPull (toBoundaryRing Δ).map (B.det _)

def values : Submodule (reg R) (Circ R) := .span _ (Set.range (boundaryCircleDet B Δ))

structure Good (c : ℕ) (A : Fam K) (v : A.Form) : Prop where
  det : ∀ {C} (k : Hom A C), Near c C.δ → ∀ x, B.det C.δ (k.map ∘ x) = k.f (v x)
  span : ∀ {C} (k : Hom A C), Off C.δ → Ideal.span (Set.range fun x => k.f (v x)) = ⊤
  thick : ∃ (E : _) (j : Hom A E), Injective j.f ∧ Near c E.δ

theorem mem_one {x : Circ R} : x ∈ (1 : Submodule (reg R) (Circ R)) ↔ x ∈ reg R :=
  Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

include hp

theorem exists_dual (hc : 2 ≤ B.c) {A E : Fam K} (j : Hom A E) (n : Near B.c E.δ) :
    ∃ (N : ℕ) (g : Fin N → A.R), (∀ {C} (k : Hom A C), Off C.δ → Ideal.span (Set.range fun i => k.f (g i)) = ⊤) ∧
      ∀ i, ∃ b s, b * B.det E.δ (j.map ∘ s) = j.f (g i) ∧ ∀ x, ∃ a, j.f a = b * B.det E.δ (j.map ∘ x) := by
  classical
  obtain ⟨N, g, s, d, e, h⟩ := exists_charts hp A.δ
  refine ⟨N, (g · ^ Fintype.card (Emb p K)), fun k o => ?_, fun i => ?_⟩
  · simp only [map_pow]; exact span_pow ((h _ _ _ k.spec k.lin).1.1 o) _
  obtain ⟨w, hw⟩ := j.exists_form hp (noH2_of_near n hc) (Matrix.detRowAlternating.compLinearMap (d i))
  refine ⟨w (B.h _), s i, ?_, fun x => ⟨_, (hw x).symm.trans (B.eq_mul_det n _ _)⟩⟩
  have : j.f (g i) ^ Fintype.card (Emb p K) • B.det E.δ = B.det E.δ (j.map ∘ s i) • w := alt_ext (j.span hp (noH2_of_near n hc)) fun x => by
    rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply, (hw x).trans (j.f.map_det (.of fun σ => d i (x σ)))]
    exact alt_sum _ (A := fun σ τ => j.f (d i (x σ) τ)) fun σ => by simpa using congrArg j.map (e i (x σ))
  simpa [B.det_h n, mul_comm] using (congrArg (· (B.h _)) this).symm

variable {Δ}

theorem values_map (l : IsLin p f) (e : ∀ u, regMap f hf (Δ u) = Δ' u) (n : Near B.c (limitFamilyOfRegular Δ).δ) (o : AvoidsH2Collisions Δ') :
    (∀ x, Circ.map f hf (boundaryCircleDet B Δ x) ∈ values B Δ') ∧
      ∀ b, (∀ x, ∃ a : reg R, a = b * boundaryCircleDet B Δ x) → ∀ y ∈ values B Δ', Circ.map f hf b * y ∈ reg S := by
  have lin : IsLin p (Circ.map f hf) := fun a => (Circ.map_const f hf _).trans (congrArg _ (l a))
  let k : Hom ⟨Δ⟩ ⟨Δ'⟩ := ⟨regMap f hf, Circ.continuous_regMap f hf, fun a => Subtype.ext (lin a), e⟩
  let r : Hom (limitFamilyOfRegular Δ) (limitFamilyOfRegular Δ') := ⟨Circ.map f hf, Circ.continuous_map f hf, lin, fun u => congrArg Subtype.val (e u)⟩
  have key x : boundaryCircleDet B Δ' (k.map ∘ x) = Circ.map f hf (boundaryCircleDet B Δ x) := by
    have := r.map_det B n ((toBoundaryRing Δ).map ∘ x)
    rwa [Hom.map_map, show (toBoundaryRing Δ).trans r = k.trans (toBoundaryRing Δ') from Hom.ext fun _ => rfl, ← Hom.map_map] at this
  refine ⟨fun x => Submodule.subset_span ⟨_, key x⟩, fun b h y hy => mem_one.1 ?_⟩
  refine (Submodule.span_le (p := .comap (LinearMap.mulLeft _ _) 1)).2 ?_ ((alt_span (k.span hp o) (boundaryCircleDet B Δ')).le hy)
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, e⟩ := h x
  exact mem_one.2 (show Circ.map f hf b * boundaryCircleDet B Δ' (k.map ∘ x) ∈ _ by rw [key, ← map_mul, ← e]; exact (regMap f hf a).2)

variable {B}

theorem values_one (N : Normal I B Φ) (n : Near B.c (limitFamilyOfRegular Δ).δ) (o : Off Δ) (e : Δ (recip Φ) = 1) : values B Δ = 1 := by
  have g := isGal_one N.frob e
  have : ⇑(boundaryCircleDet B Δ) = Algebra.linearMap _ _ ∘ I.vol Δ := funext fun x => by
    have := I.map_vol (toBoundaryRing Δ).spec g (noEps_of_noH2 o.2) (noEps_of_near (n.mono N.two)) x
    rwa [B.eq_mul_det n, N.one _ n (Units.ext (congrArg (·.1.1) e)), one_mul] at this
  rw [values, this, Set.range_comp, Submodule.span_image, Submodule.one_eq_range, ← Submodule.map_top]
  exact congrArg _ (I.span_off (A := ⟨Δ⟩) g o)

theorem values_generic (N : Normal I B Φ) (n : Near B.c (limitFamilyOfRegular Δ).δ) (x : Point p R) {d : Kˣ} {t : R} {α : Rˣ} (d1 : ‖(d : K)‖ = 1)
    (hd : (Δ d).1 = regConst t) (hα : (Δ (recip Φ)).1 = regConst α.1) (ht : ∀ c : PadicAlgCl p, x.f t ≠ algebraMap _ _ c) :
    ∃ Δ' : Kˣ →ₜ* (reg x.C)ˣ, (∀ u, regMap x.f x.cont (Δ u) = Δ' u) ∧ AvoidsH2Collisions Δ' ∧ values B Δ' = 1 := by
  obtain ⟨O⟩ := nonempty_ord (frob_unif N.frob).1 (frob_unif N.frob).2
  have ex (S : Type) [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      (j : x.C →+* S) (hj : Continuous j) (l : IsLin p j) (α : Sˣ) : ∃ D : Kˣ →ₜ* (reg S)ˣ, (D (recip Φ)).1 = regConst α.1 ∧
      (∀ u : Kˣ, ‖(u : K)‖ = 1 → (D u).1.1 = Circ.map (j.comp x.f) (hj.comp x.cont) (Δ u).1) ∧ Near B.c (limitFamilyOfRegular D).δ ∧ Off D := by
    obtain ⟨D, a, b⟩ : ∃ D : Kˣ →ₜ* (reg S)ˣ, (D (recip Φ)).1 = regConst α.1 ∧
        ∀ u : Kˣ, ‖(u : K)‖ = 1 → (D u).1.1 = Circ.map (j.comp x.f) (hj.comp x.cont) (Δ u).1 :=
      ⟨O.reset (push _ (Circ.continuous_regMap (j.comp x.f) (hj.comp x.cont)) Δ) (Units.map regConst.toMonoidHom α),
        congrArg Units.val (O.reset_unif _ _), fun u h => by rw [O.reset_unit _ _ h]; rfl⟩
    have av κ : Avoids D κ := .of_isUnit (u := d) <| by
      have := ((sub_ne_zero.2 (ht (κ d))).isUnit.map j).map regConst
      rw [map_sub, l, map_sub] at this
      rwa [show (D d).1 = regConst (j (x.f t)) from Subtype.ext (by rw [b d d1, hd]; exact Circ.map_const _ _ _)]
    exact ⟨D, a, b, n.map (Circ.continuous_map _ _) fun u h => (b u (Pow.norm_of_sub_one h)).symm, fun _ _ => av _, fun _ _ => av _⟩
  choose D D1 D2 D3 D4 using ex _ (.id _) continuous_id fun _ => rfl
  refine ⟨D (Units.map x.f.toMonoidHom α), O.ext _ (fun u h => Subtype.ext (D2 _ u h).symm)
    (by rw [hα, D1]; exact Subtype.ext (Circ.map_const _ _ _)), (D4 _).2, ?_⟩
  refine liouville (p := p) (fun α => values B (D α)) (fun S _ _ _ _ _ j hj l α => ?_)
    (values_one hp N (D3 1) (D4 1) (Units.ext ((D1 1).trans (map_one _)))) _
  obtain ⟨E, E1, E2, E3, E4⟩ := ex S j hj l α
  obtain ⟨M, s, b, one, hb⟩ : ∃ (M : ℕ) (s : Fin M → _) (b : Fin M → Circ S), ∑ i, b i * boundaryCircleDet B E (s i) = 1 ∧
      ∀ i x, ∃ a : reg S, a = b i * boundaryCircleDet B E x := by
    obtain ⟨M, g, top, h⟩ := exists_dual hp B N.two (toBoundaryRing E) E3
    choose b s e a ha using h
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (top (.refl _) E4))
    exact ⟨M, s, fun i => (c i).1 * b i, (Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e i))).trans
      ((map_sum (reg S).subtype (fun i => c i * g i) _).symm.trans (congrArg Subtype.val hc)),
      fun i x => ⟨c i * a i x, (congrArg ((c i).1 * ·) (ha i x)).trans (mul_assoc _ _ _).symm⟩⟩
  refine ⟨M, _, b, one, fun i k => (hb i (s k)).elim fun a e => e ▸ a.2, fun f hf fj => ?_⟩
  obtain ⟨V1, V2⟩ := values_map hp B (hf := hf) (Δ := E) (Δ' := D (Units.map f.toMonoidHom α)) (fun a => by rw [← l, fj])
    (O.ext _ (fun u h => by ext; rw [Circ.coe_regMap, E2 u h, D2 _ u h, Circ.coeff_map, Circ.coeff_map, Circ.coeff_map]; exact fj _)
      (by rw [E1, D1]; exact Subtype.ext (Circ.map_const _ _ _))) E3 (D4 _).2
  refine le_antisymm (Submodule.span_le.2 (Set.forall_mem_range.2 fun _ => V1 _)) fun y hy =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨_, V2 _ (hb i) y hy⟩, ?_⟩
  change ∑ i, Circ.map f hf (b i) * y * Circ.map f hf _ = y
  simp only [mul_right_comm _ y, ← map_mul, ← Finset.sum_mul, ← map_sum, one, map_one, one_mul]

theorem exists_good (N : Normal I B Φ) : ∃ c ≥ B.c, ∀ C : Fam K, ∃ (A : Fam K) (_ : Hom A C) (v : A.Form), Good B c A v := by
  obtain ⟨c, hc, disc⟩ := exists_disc hp (frob_unif N.frob).1 (frob_unif N.frob).2 B.c
  obtain ⟨d, d1, d2, d3⟩ := exists_normOne K hp
  refine ⟨c, hc, fun C => ?_⟩
  obtain ⟨A, k, gen⟩ := exists_generic C d1 d3
  obtain ⟨Δ, ev, const, n, link⟩ := disc A
  have n' := n.mono hc
  have key b (hb : b ∈ Set.range (boundaryCircleDet B Δ) ∨ ∀ x, ∃ a : reg A.R, a = b * boundaryCircleDet B Δ x) : b ∈ reg A.R := fun i hi => by_contra fun ne => by
    obtain ⟨x, x0, hx⟩ := gen _ ne
    obtain ⟨Δ', e, o, one⟩ := values_generic hp N n' x (Pow.norm_of_sub_one d1) (const d (.inr ⟨d1, d2⟩)) (const _ (.inl rfl)) hx
    obtain ⟨V1, V2⟩ := values_map hp B x.lin e n' o
    simp only [one, mem_one] at V1 V2
    suffices Circ.map x.f x.cont b ∈ reg x.C from x0 (by rw [← this i hi, Circ.coeff_map])
    rcases hb with ⟨y, rfl⟩ | h
    exacts [V1 y, by simpa only [mul_one] using V2 b h 1 (one_mem _)]
  obtain ⟨v, hv⟩ : ∃ v : Fam.Form ⟨Δ⟩, ∀ x, (toBoundaryRing Δ).f (v x) = B.det _ ((toBoundaryRing Δ).map ∘ x) :=
    ⟨⟨⟨fun x => ⟨_, key _ (.inl ⟨x, rfl⟩)⟩, fun _ _ _ _ => Subtype.ext ((boundaryCircleDet B Δ).map_update_add ..),
      fun _ _ _ _ => Subtype.ext ((boundaryCircleDet B Δ).map_update_smul ..)⟩, fun _ _ _ a b => Subtype.ext ((boundaryCircleDet B Δ).map_eq_zero_of_eq _ a b)⟩, fun _ => rfl⟩
  refine ⟨⟨Δ⟩, ev.trans k, v, fun {C} l m x => ?_, fun {C} l o => ?_, _, toBoundaryRing Δ, Subtype.val_injective, n⟩
  · obtain ⟨E, E₁, a, b, j, r, nE, inj, e1, e2⟩ := link C l m
    obtain rfl : a.trans b = l := Hom.ext e1
    rw [← Hom.map_map, b.map_det B nE]
    refine congrArg b.f (inj ?_)
    rw [← j.map_det B nE, Hom.map_map, show a.trans j = (toBoundaryRing Δ).trans r from Hom.ext e2, ← Hom.map_map, r.map_det B n', ← hv]
    exact (e2 _).symm
  · obtain ⟨M, g, top, h⟩ := exists_dual hp B N.two (toBoundaryRing Δ) n'
    refine eq_top_mono (Ideal.span_le.2 (Set.forall_mem_range.2 fun i => ?_)) (top l o)
    obtain ⟨b, s, e, hb⟩ := h i
    rw [← hv] at e
    exact Ideal.mem_of_dvd _ (map_dvd l.f (Dvd.intro_left (a := v s) ⟨b, key b (.inr hb)⟩ (Subtype.ext e))) (Ideal.subset_span ⟨s, rfl⟩)

end ArtinSoluble.L.Blk.BlockVolumeForm
