import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.LowerTori
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.SmoothStalk
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.FlatLocalMap
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} (H : IsReal Pa Th) (a : At Pa σ 𝔤 c)

theorem tors_le : (tors O _).map (σ.δ.map a.f) ≤ maximalIdeal a.R := by
  rw [Sheet.map_pt, Ideal.map_le_iff_le_comap, a.centre]
  exact (Sh.low_le.1 σ.ker.ge).2.1.trans (Ideal.ker_le_comap _)

include H
theorem exists_level (lo : j.1 ≤ m) (hi : m ≤ n + 1) : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (y : (ℕ → S.𝔸 O (m + 1)) →+* A) (ι : A →+* a.R) (V : _),
    IsStalk p (base y) (residue A) ∧ IsLocalHom ι ∧ Function.Surjective ((residue a.R).comp ι) ∧ ι.comp y = movedPointPullback a.pt (head S (m + 1) _) ∧
    (σ.δ.map a.f).pull (head S (m + 1) _) = (base y).map ι ∧ Common.Smooth ι V ∧ V ⊔ ((tors O _).map (base y)).map ι = (tors O _).map (σ.δ.map a.f) ∧
    ∀ e, a.T e (m + 1) = (Pa.movedModuleIdeal a.z e (.id _) y).map ι := by
  have g (e) := (good_head (m := m + 1) H a e (by omega) (by omega)).pull H.imports
  have hp := PComplete.mem_maximalIdeal p a.R
  obtain ⟨A, _, _, _, y, ι, st, loc, su, eq, ul⟩ := MovedPoints.lowStalk (S := S) hp (movedPointPullback a.pt (head S (m + 1) _))
  have b : (σ.δ.map a.f).pull (head S (m + 1) _) = (base y).map ι := by rw [← base_pt]; exact congrArg base eq.symm
  obtain ⟨V, sm, hV⟩ := SmoothStalk.smooth_head (x := σ.δ.map a.f) (by omega) hp (a.stalk.etale.comp σ.stalk.etale) st.etale b su (tors_le a)
  refine ⟨A, _, ‹_›, y, ι, V, st, loc, su, eq, b, sm, hV, fun e => ?_⟩
  have u : MovedPoints.IsUltraMove Pa a.z ((ContinuousMonoidHom.id _).comp (head S _ _)) y := ⟨H.imports, σ.large, (g e).1.ultra.imp fun _ h => ⟨h.1, ul _ _ _ h.2⟩⟩
  rw [← ((MovedPoints.good_map u ι).1 (eq ▸ (g e).1)).movedModuleIdeal_comp H.imports ι, eq, (g e).2, At.T]

theorem circ_all {l : Fin (n + 1)} (le : j ≤ l) {e' d} {μ : Iwasawa a.R S.LevelClassGroup}
    (ru : IsRankStep S (fun x => a.f (σ.δ.chr (S.emb l.succ x))) d (S.int μ) (a.T e' (l + 1)) (a.T e (l + 2))) : Reg (a.T₀ e (l + 2)) (p : a.R) ∧
    ∀ b ∈ S.U, IsUnit (S.der μ (S.kummerClass b)) → ∃ γ, Ann (a.T₀ e (l + 2)) (a.f (σ.u l.succ b)) γ ∧
      a.T₀ e (l + 2) ⊔ Ideal.span {a.f (σ.u l.succ b), γ} = a.T₀ e (l + 2) ⊔ Ideal.span {a.f (σ.u l.succ b), S.int μ F.dε} := by
  obtain ⟨A, _, _, _, y, ι, o, -, -, k⟩ := exists_over H a le
  have := FFinite.of_completeNoetherianLocal p A
  have := FFinite.of_completeNoetherianLocal p a.R
  have em (x) : ((σ.δ.map a.f).chr (head S (l + 2) _ (S.emb (Fin.last _) x)) : a.R) = a.f (σ.δ.chr (S.emb l.succ x)) := by
    rw [Sh.head_emb (by omega), Pt.coe_chr_map]; rfl
  obtain ⟨B, _, _, z, g, V, -, _, -, -, pt, sm, hV, T⟩ := exists_level (m := l + 1) H a (by omega) (by omega)
  obtain ⟨-, reg, an⟩ := o.circ (μ := μ) (e := d) (k e').2.1 (by simp only [em, ← (k _).2.2]; exact ru) (central (m := l + 1) H a e (by omega) (by omega))
    (J := (Pa.movedModuleIdeal a.z e (.id _) z ⊔ (tors O _).map (base z)).map g) (by rw [Ideal.map_sup, T, pt, Sheet.map_pt])
  rw [At.T₀, T, ← hV, sup_left_comm, ← Ideal.map_sup]
  generalize Pa.movedModuleIdeal a.z e (.id _) z ⊔ (tors O _).map (base z) = J at *
  have := Common.isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal a.R).ne_top (le_sup_left.trans (hV.le.trans (tors_le a))))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := V))
  have key {t x} {K : Ideal a.R} (h : ∀ x, g t * x ∈ J.map g → x ∈ K) (k : g t * x ∈ V ⊔ J.map g) : x ∈ V ⊔ K :=
    sup_le_sup_left Ideal.map_comap_le V (Common.Smooth.mk_mem.1 (ArtinAllFieldsProofs.AugmentedRing.colon_map (x := t) (I := K.comap g) sm.flat
      (fun z m => h _ (map_mul g t z ▸ Ideal.mem_map_of_mem g m)) (Common.Smooth.mk_mem.2 k)))
  refine ⟨fun x h => key (t := p) (by rwa [map_natCast]) (by rwa [map_natCast]), fun b hb un => ?_⟩
  obtain ⟨γ, g1, -, g2⟩ := an b hb un (a.f (σ.u l.succ b)) (by rw [em, Spot.u, map_sub, map_one])
  refine ⟨γ, fun x => ⟨fun h => ?_, fun h => ?_⟩, by rw [sup_assoc, g2, sup_assoc]⟩
  · have : a.f (σ.u l.succ b) = g ((base z).chr (S.emb (Fin.last _) b) - 1) := by
      rw [g.map_sub, ← Pt.coe_chr_map, ← pt, Pt.chr_pull, em, Spot.u, map_sub, map_one, map_one]
    rw [this] at g1 h
    rw [sup_assoc]; exact key (fun x => (g1 x).1) h
  rw [sup_assoc] at h
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 h
  rw [mul_add]; exact Submodule.add_mem_sup (V.mul_mem_left _ hx) ((g1 w).2 hw)

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
