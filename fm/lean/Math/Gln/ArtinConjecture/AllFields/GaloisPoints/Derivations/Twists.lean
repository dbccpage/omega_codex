import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.ConstantTerm
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open ArtinSoluble ArtinSoluble.CA Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k]

theorem eventually_mem {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (L : F.G → V →ₗ[k] k) (R : F.G → Prop)
    (h : ∀ y g, F.ε g = 1 → R g → L g y ≠ 0 → ∃ U, IsTest S U ∧ ∀ g ∈ U, R g ∧ L g y ≠ 0) :
    ∀ᶠ T in big F, ∀ y, (∀ w ∈ T.primes, Fresh w S → R (frob w) → L (frob w) y = 0) → ∀ g, F.ε g = 1 → R g → L g y = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : Submodule k V, ∀ y, y ∈ W ↔ ∀ g, F.ε g = 1 → R g → L g y = 0 :=
    ⟨⨅ (g) (_ : F.ε g = 1) (_ : R g), LinearMap.ker (L g), by simp⟩
  refine (eventually_detects (S := S) (fun g => ⨅ _ : R g, (LinearMap.ker (L g)).map W.mkQ) fun y hy => ?_).mono fun T H y hy => ?_
  · obtain ⟨y, rfl⟩ := W.mkQ_surjective y
    simp only [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hW, not_forall] at hy
    obtain ⟨g, a, b, c⟩ := hy
    obtain ⟨U, t, hU⟩ := h y g a b c
    refine ⟨U, t, fun g m ε H => (hU g m).2 ?_⟩
    obtain ⟨x, (hx : _ = _), e⟩ := (Submodule.mem_iInf _).1 H (hU g m).1
    simpa [hx] using (hW _).1 ((Submodule.Quotient.eq W).1 e) g ε (hU g m).1
  · exact (hW y).1 ((Submodule.Quotient.mk_eq_zero W).1 (H _ fun w a b => (Submodule.mem_iInf _).2 fun r => ⟨y, hy w a b r, rfl⟩))

theorem exists_lev (S : F.Lev) (Q : Finset F.Prime) : ∃ T : F.Lev, T.primes = S.primes ∪ Q := by
  induction Q using Finset.induction with
  | empty => exact ⟨S, by simp⟩
  | insert w Q _ ih => obtain ⟨T, h⟩ := ih; exact ⟨T.add w.place, by simp [Fld.Lev.primes_add, h]⟩

variable [CharP k p]

theorem mem_homs {ξ : F.G → k} (hm : ∀ g h, ξ (g * h) = ξ g + ξ h) (hc : IsCont A ξ) (hu : ∀ g ∈ inertiaOff F.G S.set, ξ g = 0) :
    ξ ∈ S.homs k := by
  obtain ⟨N, fg, -, c⟩ := hc
  refine ⟨hm, fun g hg => IsCont.krull fg fun n => ?_⟩
  let f : F.G →* Multiplicative k := .mk' (fun g => .ofAdd (ξ g)) hm
  have c1 := c n 1
  simp only [show ξ 1 = 0 from f.map_one, sub_zero] at c1
  refine Subgroup.mem_sInf.1 hg ((Ring.jacobson A ^ n • N).toAddSubgroup.toSubgroup.comap f)
    ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) c1, (Abelianization.commutator_subset_ker f).trans (Subgroup.ker_le_comap _ _),
    ⟨1, fun g => Subgroup.ker_le_comap _ _ ?_⟩, fun w hw g hg => Subgroup.ker_le_comap f _ (hu g ⟨w, hw, hg⟩)⟩
  exact (f.map_pow _ _).trans (show p ^ 1 • ξ g = 0 by simp)

theorem exists_twist (hp : (p : A) ∈ nonunits A) (Q : Finset F.Prime) (hQ : ∀ w ∈ Q, Fresh w S) (x : F.Prime → k)
    (hx : ∀ y ∈ (1 : MatRep F.G Unit k).cocycles A S.set, ∑ w ∈ Q, x w * y (frob w) () = 0) :
    ∃ ξ : F.G → k, (∀ g h, ξ (g * h) = ξ g + ξ h) ∧ IsCont A ξ ∧ (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) ∧
      (∀ g ∈ inertiaOff F.G (F.prime ⁻¹' (S.primes ∪ Q : Finset F.Prime)), ξ g = 0) ∧ ∀ w ∈ Q, ξ (tau w) = x w := by
  obtain ⟨T, hT⟩ := exists_lev S Q
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  have h1 : (1 : MatRep F.G Unit k).IsRep A T.set := .one hp
  have ht : (1 : MatRep F.G Unit k).tate A = 1 := (MatRep.tate_eq_dual (CharP.cast_eq_zero k p) F.mu).trans (by ext1; simp)
  obtain ⟨ev, hev⟩ : ∃ ev : F.G → (1 : MatRep F.G Unit k).cocycles A T.set →ₗ[k] k, ∀ g y, ev g y = y.1 g () :=
    ⟨fun g => ⟨⟨fun y => y.1 g (), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_comb Q (fun w => ev (tau w)) (∑ w ∈ Q, x w • ev (frob w)) fun ⟨y, hy⟩ H => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hev] at H ⊢
    refine hx y ⟨hy.mul, hy.cont, fun g ⟨w, (hw : w ∉ S), hg⟩ => ?_⟩
    by_cases m : w ∈ T
    swap; · exact hy.unr g ⟨w, m, hg⟩
    have m : F.prime w ∈ Q := by rw [← T.prime_mem_primes, hT] at m; simpa [hw] using m
    have d := (hQ _ m).deep.marked
    let u : F.G := ⟨_, F.mover_mem w⟩
    obtain ⟨g', (z : y g' = 0), e⟩ := d.isTau.I_le (K := F.K) d.moving (isClosed_map_subtype (H := hy.zeros) hy.cont.isClosed_zero)
      ⟨tau _, funext fun _ => H _ m, rfl⟩ (show (u * g * u⁻¹).1 ∈ (F.prime w).place.I ⊓ F.G from
        Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 hg, Subtype.prop _⟩)
    rw [Subtype.ext e] at z
    simpa [hy.mul, hy.inv] using z
  have (w : F.Prime) : ∃ z : (1 : MatRep F.G Unit k).localOneCocycles A w.place, (w ∉ Q → z = 0) ∧
      (w ∈ Q → ∀ h, z.1 ⟨tau w, h⟩ () = x w) ∧ ∀ y ∈ ((1 : MatRep F.G Unit k).tate A).cocycles A T.set,
      Tate.pair A z.1 (Tate.loc w.place y) = if w ∈ Q then x w * y (frob w) () - f w * y (tau w) () else 0 := by
    by_cases m : w ∈ Q
    swap
    · exact ⟨0, fun _ => rfl, fun h => (m h).elim, fun y hy =>
        (((h1.isTate w.place).form (K := F.K) k).map_zero₂ ⟨_, Tate.loc_mem hy _⟩).trans (if_neg m).symm⟩
    have d := (hQ _ m).deep
    have un := w.place.I_le_D.trans (hQ _ m).split
    obtain ⟨z, hz, zτ, zφ⟩ : ∃ z ∈ (1 : MatRep F.G Unit k).localOneCocycles A w.place, (∀ h, z ⟨tau w, h⟩ () = x w) ∧ ∀ h, z ⟨frob w, h⟩ () = f w := by
      obtain ⟨c, cτ, cφ, -⟩ := d.marked.exists_coords (K := F.K)
      have cc := continuous_toAdd.comp (map_continuous c)
      exact ⟨fun g _ => ψ (c g).toAdd.1 • x w + ψ (c g).toAdd.2 • f w, ⟨fun g h => by ext; simp [add_smul]; abel,
        .pi fun _ => ((IsCont.padic hp ψ cc.fst).smul (.const _)).add ((IsCont.padic hp ψ cc.snd).smul (.const _)), by simp⟩,
        fun h => by simp [cτ ⟨_, h⟩ rfl], fun h => by simp [cφ ⟨_, h⟩ rfl]⟩
    refine ⟨⟨z, hz⟩, fun h => (h m).elim, fun _ => zτ, fun y hy => ?_⟩
    have := (h1.isTate w.place).pair_deep (K := F.K) hz (Tate.loc_mem hy _) (τ := ⟨tau w, tau_mem d.not_wild, (tau w).2⟩)
      (φ := ⟨frob w, frob_mem w, (frob w).2⟩) d.marked un ψ
    simp [(isTau_tau d.not_wild).2 un, Tate.md_eq_dotProduct, ht] at this
    rw [if_pos m]; exact this.trans (congrArg₂ (· * _ - · * _) (zτ _) (zφ _))
  choose z z0 zτ zp using this
  obtain ⟨y, hy, H⟩ := Tate.exists_global (K := F.K) (E.complex.mono F.le) T.isLevel (isReps T) h1 (fun w => z w) fun y hy => by
    rw [Finset.sum_coe_sort T.primes fun w => Tate.pair A (z w).1 (Tate.loc w.place y)]
    simpa [zp _ y hy, hT, hev, sub_eq_zero] using (hf ⟨y, ht ▸ hy⟩).symm
  have K (w) (hw : w ∈ S.primes ∪ Q) (g : F.G) (hg : g ∈ Dec w) : (z w).1 ⟨g, hg, g.2⟩ = y g := by
    obtain ⟨m, hm⟩ := H ⟨w, hT ▸ hw⟩
    exact sub_eq_zero.1 ((congrFun hm ⟨g, hg, g.2⟩).symm.trans (by simp))
  refine ⟨fun g => y g (), fun g h => by simp [hy.mul], hy.cont.apply _, fun v hv g hg => ?_, fun g ⟨w, hw, hg⟩ => ?_, fun w hw => ?_⟩
  · beta_reduce; rw [← K v (by simp [hv]) g hg, z0 v fun h => (hQ v h).notMem hv]; rfl
  · exact congrFun (hy.unr g ⟨w, by simpa [← hT] using hw, hg⟩) _
  · beta_reduce; rw [← K w (by simp [hw]) _ (tau_mem (hQ w hw).deep.not_wild)]; exact zτ w hw _

end ArtinAllFields.Gal.GaloisPointDerivations
