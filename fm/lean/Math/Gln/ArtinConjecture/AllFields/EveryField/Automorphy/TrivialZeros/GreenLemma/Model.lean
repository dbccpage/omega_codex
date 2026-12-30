import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.ModelJet
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}

theorem ModelExistence₂.eventually_deepLE_and_le_moduli {X Q T₀ : D.K.Lev} (l : X ⊔ Q ≤ S) (d : S.DeepLE T₀) : ∀ᶠ T in Companions₂.mods X S Q, S.DeepLE T ∧ T₀ ≤ T := fun S' d' => by
  obtain ⟨T, a, v, -⟩ := MC.exists_deepLE_vis_tameKer_ne_top (l.trans d'.le) (T := S' ⊔ T₀) ⟨le_sup_left, fun w m n => d.deep w (Or.resolve_left m n) (n <| d'.le ·)⟩
  have d := MC.Annihilation.deep_trans d' (MC.Annihilation.deepLE_of_isVisibleExtension v)
  exact ⟨T, d, v, fun T' v => ⟨MC.Annihilation.deep_trans d (MC.Annihilation.deepLE_of_isVisibleExtension v), le_sup_right.trans (a.le.trans (MC.Annihilation.deepLE_of_isVisibleExtension v).le)⟩⟩

variable (N σ) in
theorem ModelExistence₂.aims_ge {T₀} (d : (k.X ⊔ S).DeepLE T₀) : ∀ᶠ a in σ.aims S N, IsJetTarget S a ∧ T₀ ≤ a.T := by
  obtain ⟨q, f, -⟩ := ChebotarevFrobenius.exists_near (g := 1) T₀ (map_one _)
  exact eventually_bind.2 <| (eventually_deepLE_and_le_moduli (by simp [wildLev_le]) (MC.Annihilation.deep_trans d (T₀.deepLE_add f.deep))).mono fun T h => eventually_bind.2 <| .of_forall fun r =>
    eventually_iSup.2 fun lam => eventually_iSup.2 fun t => eventually_map.2 <| eventually_inf_principal.2 <| .of_forall fun x m =>
      ⟨⟨h.1, ⟨_, h.2 (T₀.mem_add_self _), f.deep.not_wild⟩, t, m.1, m.2.1, m.2.2⟩, (T₀.le_add _).trans h.2⟩

variable (S N σ) in
theorem eventually_isJetTarget : ∀ᶠ a in σ.aims S N, IsJetTarget S a := (ModelExistence₂.aims_ge N σ (.refl _)).mono fun _ h => h.1

variable (S N σ) in
theorem eventually_line : ∀ᶠ a in σ.aims S N, (∃ q, Adm S a.T a.g q) ∧ ∀ q, Adm S a.T a.g q → ∃ τ : Line k S, a.MatchesLineData τ ∧ τ.q.1 = q := by
  obtain ⟨T₀, d, H⟩ := ModelEigenvalues.exists_carry (k.X ⊔ S)
  refine (ModelExistence₂.aims_ge N σ d).mono fun a ⟨h, l⟩ => ⟨ModelEigenvalues.exists_adm (le_sup_right.trans h.deep.le) h.eps, fun q ad => ?_⟩
  obtain ⟨ξ, t, ne⟩ := H _ l q ad.deep ad.out
  have hom := ArtinSoluble.C.Lev.isHom_dir (K := D.K.K) a.lam
  obtain ⟨lam, e⟩ := MC.Annihilation.exists_cl (S := a.T.add q.place) (hom.mono (a.T.le_add _))
  have e (g) : lam ((a.T.add q.place).toCl g) = a.lam (a.T.toCl g) := (congrFun e g).symm
  refine ⟨⟨a.T, a.T.add q.place, h.deep, a.T.deepLE_add ad.deep, h.ne, ⟨q, ad.deep.not_wild⟩, ?_, lam, ξ,
    ⟨fun w m g k => (e g).trans (h.tame.triv w m g k), fun w m g k => (e g).trans (hom.unr w (m ▸ mt a.T.mem_primes.2 ad.out) g k)⟩,
    ⟨fun w m => t.triv w (.inl m), nofun⟩, ?_, ne.trans_ne (one_ne_zero (α := ℤ_[p]))⟩, ⟨rfl, e, ad.cl, ad.conj⟩, rfl⟩
  · ext v
    simp only [Finset.mem_sdiff, a.T.primes_add, D.K.prime_place, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, h ▸ ad.out⟩⟩
  · rw [e, ad.cl, h.lam]

theorem nonempty_mod (ok : Ok C k) (jet : IsJet σ P i x η) (h : IsJetTarget S a) (via : a.Via P) : Nonempty (Mod S x η a) := by
  obtain ⟨⟨e, pos, m⟩, root⟩ := via
  have sep := (ModelExistence₂.separable (E := N.E) (ModelExistence₂.isLocal P.z) (le_sup_left.trans P.flag) P.apart pos
    (Subgroup.topologicalClosure_mono (by first | exact Subgroup.closure_le_normalClosure | exact le_rfl) m)).of_dvd <| Polynomial.map_dvd _ <|
    ModelExistence₂.sub_dvd P.z (c := 0) (k := 2 * D.b) (by omega)
      (fun j m => P.flag (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j (show j.1 = 2 * D.b by obtain m | m := m <;> omega))))) a.g
  have eq : (x.sol.mat a.g).charpoly.map R.r.toRingHom = (((uP O D Empty _).map P.a).mat a.g).charpoly.map (algebraMap N.E.Λ N.E.κ) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, ModelExistence₂.mat_map _ R.r.toRingHom x.res, ModelExistence₂.mat_map _ _ fun _ => rfl, jet.pt]
  replace sep := (congrArg Polynomial.Separable eq).mpr sep
  obtain ⟨β, rβ, root⟩ := ModelExistence₂.exists_root sep (α := algebraMap N.E.Λ N.E.κ a.α) (by rw [eq]; exact root.map)
  have one : ∀ g, R.r (η g) = 1 := σ.𝒯.onto.forall.2 fun s => by
    have e := congrArg R.r (jet.eq s)
    have u : IsUnit (σ.chr i s) := IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _
      (sub_mem_comm_iff.1 (Pl.uP_mem' (O := O) (D := D) (J := Empty) (.inl (.loc (.par (.δ _ _ i))))))
    replace e := e.trans ((Lat.r_const (E := N.E) (R := R) (x.pt (σ.chr i s))).trans (x.res _).symm)
    rw [map_mul] at e
    exact (mul_eq_right₀ ((u.map x.f).map R.r).ne_zero).1 e
  obtain ⟨B, _, _, _, _, ι, res, f, η', b, _, _, _, lf, inj, hr, hf, hη, rfl⟩ := ModelExistence₂.exists_ring x (ModelExistence₂.isLocal (B := N.Λ) x.pt) jet.cont one rβ
  have hp : (p : B) ∈ IsLocalRing.maximalIdeal B := map_natCast (algebraMap N.Λ B) p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p N.Λ)
  have : PComplete p B := .of_mem _ hp
  obtain ⟨y, hy, rep, y1⟩ := ModelExistence₂.exists_rep (S := S) lf (fun r m => inj ((hf r).trans (Eq.trans (jet.sol m) ι.toRingHom.map_zero.symm))) hp
  replace hy (g) : (y g).map ι.toRingHom = x.sol.mat g := by rw [hy]; exact ModelExistence₂.mat_map _ _ hf g
  obtain ⟨ψ, ψ1, rfl⟩ := ModelExistence₂.exists_power (p := p) (ModelEigenvalues.root_mem inferInstance (y1 a.g) (t := b)
    (.of_map (f := ι.toRingHom) (by rwa [← Matrix.charpoly_map, hy]) inj)) k.dual
  obtain ⟨y, rep, y1, hy⟩ : ∃ y : MatRep D.K.G (Fin (2 * D.b + 1)) B, y.IsRep B S.set ∧ (∀ g m n, (y g - 1) m n ∈ IsLocalRing.maximalIdeal B) ∧
      ∀ g, (y g).map ι.toRingHom = k.rep x.sol.mat g := by
    unfold Kind.rep
    split_ifs
    exacts [⟨y.dual, rep.dual, fun g m n => by rw [← Matrix.transpose_one]; exact y1 g⁻¹ n m, fun g => congrArg Matrix.transpose (hy g⁻¹)⟩, ⟨y, rep, y1, hy⟩]
  obtain ⟨j, hj, -⟩ := ok.wi σ.v
  exact ⟨{
    B, i := ι.toRingHom, comm := ι.commutes, inj, res, res_eq := hr, aim := h, j := (algebraMap N.Λ B).comp ((algebraMap O N.Λ).comp j), j_eq := hj ▸ rfl
    y, isRep := rep, y_one := y1, y_eq := hy, η', η_one := fun g => Subtype.ext ((hr _).symm.trans (hη g ▸ one g)), η_eq := hη, ψ, ψ_one := ψ1
    ψ_res := Subtype.ext ((hr _).symm.trans rβ), root, simple := by rwa [← Matrix.charpoly_map] at sep }⟩

namespace Mod
variable (M : Mod S x η a)
theorem Y_def (g) : M.Y g = ((M.η' (a.r.φ (a.T.toCl g))).1 * M.ψ (a.lam (a.T.toCl g))) • M.y g := rfl

theorem small : MC.Small a.T M.Y := by
  have one (c) : (M.η' (a.r.φ c)).1 * M.ψ (a.lam c) - 1 ∈ IsLocalRing.maximalIdeal M.B := by
    rw [← mul_one 1]
    refine Ideal.mul_sub_mul_mem _ (fun u => ?_) (M.ψ_one _)
    exact (u.map M.res).ne_zero (by rw [map_sub, M.η_one, map_one, sub_self])
  refine ⟨(M.isRep.mono (T := a.T.set) fun _ m => M.aim.deep.le (.inr m)).twist_cl (MC.Det.isCont_char (p := p) (G := a.T.LevelClassGroup) _ one), fun g m n => ?_, M.aim.ne⟩
  have := Ideal.mul_sub_mul_mem _ (one (a.T.toCl g)) (M.y_one g m n)
  rwa [one_mul] at this

theorem cpt_eq (g) : (cpt M.Y σ.v g).map M.i = σ.rep x η g := by
  change (M.Y (D.B.loc D.K.K σ.v.emb g)).map M.i = _
  rw [Y_def, a.r.here, M.aim.tame.triv _ (k.X.isLevel.pPlaces_subset (D.B.place_mem _)) _ (MC.Annihilation.loc_mem_D σ.v g), map_one, Units.val_one, mul_one,
    Matrix.map_smul' _ _ _ M.i.map_mul, M.η_eq, M.y_eq, Site.rep]

theorem ρ_eq {g} (h : a.T.toCl g = a.T.toCl a.g) : M.ρ g = (M.Y g).map (algebraMap _ _) := by
  have e : D.K.ε g = 1 := by rw [← a.T.desc_toCl a.T.has_ε, h, a.T.desc_toCl a.T.has_ε, M.aim.eps]
  have f : a.r.φ (a.T.toCl g) = 1 := h ▸ M.aim.φ
  refine Matrix.ext fun m n => ?_
  change (Iwasawa.univChar _ _ (a.r.φ (a.T.toCl g))).1 * algebraMap (PowerSeries M.B) (𝕀 M.B σ.𝒯.G)
    ((MC.onePow M.B (MC.unitLog₂ (D.K.ε g) / σ.𝒯.d (a.r.φ (a.T.toCl g)))).1 * algebraMap _ _ (M.Y g m n)) = _
  simp only [e, f, map_one, div_one, Units.val_one, one_mul]
  exact (IsScalarTower.algebraMap_apply ..).symm

theorem eigen : (M.Y a.g).charpoly.IsRoot 1 ∧ M.res ((M.Y a.g).charpoly.derivative.eval 1) ≠ 0 := by
  have key (g) (e : (k.rep x.sol.mat g).charpoly = (x.sol.mat a.g).charpoly) (h : M.Y g = (M.ψ (.ofAdd (if k.dual then 1 else -1)))⁻¹.1 • M.y g) :
      ModelEigenvalues.Simple (1 - M.Y g) (RingHom.ker M.res) := by
    have r := M.root
    have s : ((x.sol.mat a.g).map R.r.toRingHom).charpoly.Separable := M.simple
    generalize M.ψ _ = β at r h
    rw [← M.y_eq, Matrix.charpoly_map] at e
    rw [Matrix.charpoly_map] at s
    rw [← e] at r s
    have s := s.aeval_derivative_ne_zero (x := R.r.toRingHom (M.i β)) r.map
    simp only [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map_apply] at s
    have := ((ModelEigenvalues.simple_iff (I := RingHom.ker M.res)).2 ⟨r.of_map M.inj, fun z => s ((M.res_eq _).trans (congrArg Subtype.val z))⟩).smul β⁻¹
    rwa [smul_sub, smul_smul, Units.inv_mul, one_smul, ← h] at this
  have l : a.lam (a.T.toCl a.g) = .ofAdd 1 := M.aim.lam
  refine (ModelEigenvalues.simple_one (I := RingHom.ker M.res)).1 ?_
  unfold Kind.rep at key
  split_ifs at key
  · exact (key a.g⁻¹ (by rw [inv_inv, Matrix.charpoly_transpose]) (by simp only [Y_def, map_inv, l, M.aim.φ, map_one, inv_one, Units.val_one, one_mul])).inv
      (map_mul_eq_one M.Y (mul_inv_cancel _))
  · exact key _ rfl (by rw [Y_def, l, M.aim.φ, map_one, Units.val_one, one_mul, ofAdd_neg, map_inv, inv_inv])

theorem charpoly_adm {q} (h : Adm S a.T a.g q) : (M.Y (frob q)).charpoly = (M.Y a.g).charpoly := by
  rw [Y_def, Y_def, h.cl]
  exact ModelEigenvalues.charpoly_conj M.isRep M.y_one h.conj _

theorem exists_vec {q} (h : Adm S a.T a.g q) : ∃ e ℓ, M.Y (frob q) *ᵥ e = e ∧ ℓ ᵥ* M.Y (frob q) = ℓ ∧ M.res (ℓ ⬝ᵥ e) ≠ 0 :=
  ModelEigenvalues.Simple.exists_vec (ModelEigenvalues.simple_one.2 (M.charpoly_adm h ▸ M.eigen)) (RingHom.ker_isPrime M.res)

theorem nonempty_pos : Nonempty M.Pos := by
  have := Fact.mk D.B.seven_le
  obtain ⟨m⟩ := An.Two.nonempty M.B σ.𝒯.ℓ_eq
  obtain ⟨c, h⟩ := MC.exists_farPos (MC.Half σ.v × Fin (2 * D.b + 1)) k.t (M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K)) σ.𝒯.E σ.𝒯.π (cpt M.Y σ.v) D.K.odd σ.𝒯.top σ.𝒯.isLocal
    (fun i j => (M.small.isRep.cont i j).comp (D.B.loc D.K.K σ.v.emb).continuous) (fun _ => M.small.one _) (MC.card_half σ.v)
  exact ⟨m.default, c, h⟩

theorem cycles (m : M.Pos) : MC.IsCycles (An.Two.of _ _) M.ρ m.conds := fun v i => by
  have := Fact.mk D.B.seven_le
  obtain rfl | ne := eq_or_ne v σ.v
  · rw [Pos.conds, Function.update_self, a.r.cpt_here]
    exact ModelExistence₂.cycle_map (m.far.isPos.cycle i) m.here fun _ _ _ => m.here_of _
  · rw [Pos.conds, Function.update_of_ne ne, a.r.cpt_away ne]
    exact ModelExistence₂.cycle_map ((Companions₂.isPos_away (t := k.t) (j := M.j) M.small v).2.cycle i) m.away fun _ _ _ => m.away_of _
end Mod

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
