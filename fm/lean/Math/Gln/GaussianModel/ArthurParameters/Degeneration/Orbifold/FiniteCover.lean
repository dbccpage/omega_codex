import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.BlowUp
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.VarietyCover
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.FinitePullback

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering Function
variable {k Γ H : Type} [Field k] {X V W : Variety k} [Group Γ] [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ Γ H} {C : X.Covering Γ}

theorem against_eq_zero [Algebra.FiniteType k W.A] [V.Projective] {D : W.Covering Γ} [D.Smooth] (f : Map V W) [f.Linear] [f.Affine] [(D.comap f).Smooth]
    {x z} (e : f.pt x = z) (hz : z ∈ D.Z) [(W.cut z.ideal).Projective] (sz : (W.cut z.ideal).SmoothAlong ⊥) (sx : (V.cut x.ideal).SmoothAlong ⊥) {φ}
    (low : (D.hom (W.cutMap z.ideal)).pull φ ∈ below _ ρ 1) (h : (D.comap f).against ρ x ((D.hom f).pull φ) = 0) :
    (D.comap (W.cutMap z.ideal)).degreeOn ρ (generic _) ((D.hom (W.cutMap z.ideal)).pull φ) = 0 := by
  let F := (D.hom f).comp (hom _ (V.cutMap x.ideal))
  let i := F.toMap.toCut z.ideal fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (core_le (X := W) (I := x.ideal.comap f.ring) (e.ge m))
  have pt y : (W.cutMap z.ideal).pt (i.pt y) = F.pt y := (Map.pt_comp ..).symm
  let j : ((D.comap f).comap (V.cutMap x.ideal)).Hom (D.comap (W.cutMap z.ideal)) :=
    ⟨i, fun {y} => by rw [F.mem_Z, ← pt]; exact (D.hom _).mem_Z.symm, fun m l => by rw [F.move_eq m l, ← pt, ← pt]; rfl⟩
  have : (D.comap (W.cutMap z.ideal)).Smooth := ⟨sz.mono (by simp)⟩
  have : ((D.comap f).comap (V.cutMap x.ideal)).Smooth := ⟨sx.mono (by simp)⟩
  have : j.Linear := ⟨Map.Linear.commutes (f := f.comp (V.cutMap _))⟩
  have : j.Affine := ⟨(Ideal.map_map ..).trans_le (Map.Affine.out (f := f.comp (V.cutMap _)))⟩
  have gen : i.pt (generic _) = generic _ := W.pt_cut_injective _ (by rw [pt]; simpa [F])
  have := j.degreeOn_pull_of_finite (j.surjective_of_le fun y => ⟨_, gen.trans_le (generic_le y)⟩) ((D.hom _).mem_Z.2 (by simpa using hz)) low
  rw [← Stack.pull_comp, show (D.hom _).comp j = (D.hom f).comp (hom _ (V.cutMap x.ideal)) from rfl, Stack.pull_comp, ← Nat.cast_smul_eq_nsmul ℂ] at this
  exact (smul_eq_zero.1 (this.symm.trans h)).resolve_left (mod_cast (j.degreeAt_pos _).ne')

theorem HardFree.lefschetz [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hard : HardFree C ρ) : Lefschetz C ρ := by
  intro W _ _ θ orb D _ _ r covers ω gen ⟨a, ha, free⟩ z hz _ sz ⟨w, hw, m, special⟩ φ fixed low
  have s₀ {y} (m : y ∈ D.Z) : IsQuotientSmoothAt k y.ideal ⊥ := isQuotientSmoothAt_bot.2 (Smooth.out y m)
  have s₁ := smoothAlong_cut.1 sz
  have s₂ {y} (l : z ≤ y) : IsQuotientSmoothAt k y.ideal (.span {w}) := by
    obtain ⟨x, le, max⟩ := y.exists_isMax
    replace l := l.trans le
    have s := s₀ (mem_Z_of_le hz l)
    refine .of_le (bot_sup_eq (Ideal.span {w}) ▸ s.cut fun _ b n h => ?_) le
    obtain ⟨b, n, h⟩ := (s₁ x l).mem_mul s l m ⟨b, n, by simpa using h⟩
    exact special x l max b n h
  have ne : w ≠ 0 := z.exists_isMax.elim fun y h e => special y h.1 h.2 1 y.ideal.one_notMem (by simp [e])
  obtain ⟨c, _⟩ := exists_projective p orb ![z.ideal, .span {w}]
  obtain ⟨y, e⟩ := c.surjective z
  obtain ⟨x, l, min⟩ := exists_minimalPrimes_le (I := z.ideal.map c.f.ring) (c.f.le_pt.1 e.ge)
  replace e : c.f.pt x = z := le_antisymm ((c.f.pt_mono l).trans e.le) (c.f.le_pt.2 min.1.2)
  have above {y} (l : x ≤ y) : z ≤ c.f.pt y := e.ge.trans (c.f.pt_mono l)
  have sm {y} (l : x ≤ y) := c.sm y (s₀ (mem_Z_of_le hz (above l)))
  have sx (y) (l : x ≤ y) : IsQuotientSmoothAt k y.ideal x.ideal := have s := (sm l).2 0 (s₁ _ (above l)); s.congr min.1.2 (s.minimal min l)
  have : c.V.Integral := .of_point x
  have : (D.comap c.f).Smooth := ⟨fun y m => isQuotientSmoothAt_bot.1 (c.sm y (s₀ ((D.hom _).mem_Z.1 m))).1⟩
  refine against_eq_zero c.f e hz sz (smoothAlong_cut.2 sx) low <| hard.along (Pre.Covers.comp (r := ⟨r.ring, r.deg, r.map_mem⟩) ⟨covers.1, covers.2⟩ c.f)
    (fun y m => c.f.mem_cone (gen _ ((D.hom _).mem_Z.1 m))) (fun i => c.f.map_mem (ha i))
    (fun G e => free G ((map_eq_zero_iff _ c.injective).1 ((MvPolynomial.eval₂_comp_left ..).trans e))) ((D.hom _).mem_Z.2 (mem_Z_of_le hz e.ge)) sx
    (c.f.map_mem hw) ((c.f.mem_pt hw).1 (e.ge m)) (fun y l => ?_) ((Stack.pull_twist (D.hom c.f) φ ω).symm.trans (congrArg _ fixed))
  exact IsQuotientSmoothAt.notMem_sq (by simpa [Ideal.map_span] using (sm l).2 1 (s₂ (above l))) (sm l).1 ((c.f.mem_pt hw).1 (above l m)) ((map_ne_zero_iff _ c.injective).2 ne)

end ArthurParameters.Cut.Orbifold₂
