import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Point
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.UniversalTwist
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sheet.LevelChange₄
open Sheet (rat mem_ratios map_pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R']
open BaseChange₃.UniversalTwistPairs (fst_pull snd_pull pull_tri)

theorem dε_tors {g : F.G} (h : IsOfFinOrder (S.toCl g)) : F.dε g = 0 := by
  obtain ⟨c, hc, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 (hc S)
  obtain ⟨m, -, q⟩ := F.q_spec
  simpa [(z g).1 (by rw [e, (f.isOfFinOrder h).eq_one']; rfl), q, (Fact.out : p.Prime).ne_zero] using F.ε_eq g

theorem snd_chr (x : Pt O (T.Tor (N + 1)) R) (g : Iwasawa R T.LevelClassGroup →+* R') (c) :
    g (algebraMap R _ (dl x (Fin.last N) (T.sec c))) * ((((x.germ T.LevelClassGroup).pull (T.divTw T N)).map g).snd.chr c : R') = g (of R c) := by
  rw [Pt.snd, Pt.chr_pull, Pt.coe_chr_map, Pt.chr_pull, show ContinuousMonoidHom.inr (T.Tor N) T.LevelClassGroup c = (1, c) from rfl, Sheet.divTw_apply,
    Pt.coe_chr (x.germ _), Pt.germ_of, ← map_mul g, ← mul_assoc, ← map_mul (algebraMap R _)]
  dsimp only
  rw [map_one, one_mul, map_inv, show dl x (Fin.last N) (T.sec c) = x.chr (T.glob (Fin.last N) c) from rfl, Units.mul_inv, map_one, one_mul]

variable [IsLocalRing R]

theorem euler_units {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) (d : S.DeepLE T) {y : Pt O (S.Tor N × S.LevelClassGroup) R} (o : Th.IsPointOfSheet y.fst)
    (le : y.fst.centre ≤ 𝔰) (H : ∀ w ∈ T, w ∉ S → ∃ φ : F.G, w.IsFrob F.G φ ∧ IsUnit ((Th.hecke y.fst (F.prime w)).eval (y.snd.chr (S.toCl φ) : R))) :
    Associated (θ.val T (y.pull (.prodMap (.id _) (lower d.le)))) (θ.val S y) := by
  refine S.induction_add (P := fun V => ∀ h : S ≤ V, Associated (θ.val V (y.pull (.prodMap (.id _) (lower h)))) (θ.val S y))
    d.le (fun h => ?_) (fun U a b w m n ih h => ?_) d.le
  · rw [show lower h = .id _ from ContinuousMonoidHom.ext fun c => by rw [← S.toCl_out c]; exact Sd.lower_toCl h _]
    exact .of_eq (congrArg _ y.pull_id)
  · obtain ⟨φ, f, k⟩ := H w m fun k => n (a k)
    have e₁ : (y.pull (.prodMap (.id _) (lower a))).fst = y.fst := by rw [fst_pull, Pt.pull_id]
    have := hθ.euler U ⟨a, fun w m => d.deep w (b m)⟩ w n (d.deep w m fun k => n (a k)) φ f (y.pull (.prodMap (.id _) (lower a))) (by rwa [e₁]) (by rwa [e₁])
    rw [e₁, snd_pull, Pt.chr_pull, Sd.lower_toCl] at this
    have ll (c) : lower a (lower (U.le_add w) c) = lower h c := by rw [← (U.add w).toCl_out c, Sd.lower_toCl, Sd.lower_toCl, Sd.lower_toCl]
    refine .trans (.of_eq (.trans ?_ this)) ((associated_unit_mul_left _ _ k).trans (ih a))
    exact congrArg _ (pull_tri y fun t => Prod.ext rfl (ll t.2)).symm

variable [IsNoetherianRing R]

variable (S R) in
theorem exists_jet [PComplete p R] : ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (q : Iwasawa R S.LevelClassGroup →+* C), Function.Surjective q ∧
    (∀ c, IsOfFinOrder c → q (of R c) = 1) ∧ ∀ μ ν, q μ ∣ q ν →
      aug R _ μ ∣ aug R _ ν ∧ Ideal.span {aug R _ ν, S.int ν F.dε} ≤ Ideal.span {aug R _ μ, S.int μ F.dε} := by
  have c := (isFn_dε (S := S)).continuous
  let l : Iwasawa R S.LevelClassGroup →+ R := .mk' (S.int · F.dε) fun μ ν => moment_add_left μ ν c
  have lm (μ ν) : l (μ * ν) = l μ * aug R _ ν + (aug R _ μ + F.q * l μ) * l ν := int_dε_mul μ ν
  have lo (t) (h : IsOfFinOrder t) : l (of R t) = 0 := by
    show S.int _ _ = _
    rw [int, measureIntegral_of c, Function.comp_apply, dε_tors (S := S) (by rwa [toCl_out]), map_zero]
  let K : Ideal (Iwasawa R S.LevelClassGroup) :=
    { carrier := {μ | aug R _ μ = 0 ∧ l μ = 0}
      zero_mem' := ⟨map_zero _, map_zero _⟩
      add_mem' := fun a b => ⟨by rw [map_add, a.1, b.1, add_zero], by rw [map_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun _ _ a => ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], by rw [smul_eq_mul, lm, a.1, a.2]; simp⟩ }
  obtain ⟨C, _, lc, q, -, su, k⟩ := Sheet.LevelChange₄.exists_quot (K.ne_top_iff_one.2 fun h => one_ne_zero ((map_one _).symm.trans h.1))
  have e (μ ν) : q μ = q ν ↔ aug R _ μ = aug R _ ν ∧ l μ = l ν := by
    rw [← RingHom.sub_mem_ker_iff, k, ← sub_eq_zero, ← sub_eq_zero (a := l μ), ← map_sub, ← map_sub]; rfl
  refine ⟨C, _, lc, q, su, fun t h => ?_, fun μ ν d => ?_⟩
  · rw [← q.map_one, ← (of R).map_one, e, aug_of, aug_of, lo t h, lo 1 .one]; exact ⟨rfl, rfl⟩
  obtain ⟨a, h⟩ := su.exists.1 d
  rw [mul_comm, ← map_mul, e, lm, map_mul] at h
  refine ⟨Dvd.intro_left _ h.1.symm, ?_⟩
  exact Sh.pair_le.2 ⟨Ideal.mem_span_pair.2 ⟨aug R _ a, 0, by rw [h.1, zero_mul, add_zero]⟩, Ideal.mem_span_pair.2 ⟨_, _, h.2.symm⟩⟩

theorem Two.span_L (W : Two Th S T) (deep : T.IsDeep) {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) {𝔱 : Ideal (T.𝔸 O (n + 1))}
    {θ' : T.BoundedMeasures 𝔱} (hθ' : Th.IsKatz θ') {x : Pt O (T.Tor (n + 1 + 1)) R} {ρ} (e : x.pull (T.trunc _) = ρ) (e₀ : (dn S x).pull (S.trunc _) = dn S ρ)
    (on : Th.IsPointOfSheet ρ) (hρ : IsRaise Th S ρ) (le : (dn S ρ).centre ≤ 𝔰) (le' : ρ.centre ≤ 𝔱) (un : T.Unr S x) (iu : T.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x)
    (tor : tors O _ ≤ RingHom.ker x) (s : SeparatesCharacters₂ T (dn S x)) : aug R _ (θ'.L x) ∣ aug R _ (θ.L (dn S x)) ∧
    Ideal.span {aug R _ (θ'.L x), T.int (θ'.L x) F.dε} = Ideal.span {aug R _ (θ.L (dn S x)), S.int (θ.L (dn S x)) F.dε} := by
  have := on.1.pComplete
  obtain ⟨C, _, _, q, su, qt, H⟩ := exists_jet S R
  rw [← int_lower isFn_dε W.le, ← aug_push (lower W.le)]
  obtain ⟨q', hq⟩ : ∃ q', q' = q.comp (push R (lower W.le)).toRingHom := ⟨_, rfl⟩
  suffices a : Associated (q' (θ'.L x)) (q (θ.L (dn S x))) by subst hq; exact (H _ _ a.dvd).imp_right (H _ _ a.symm.dvd).2.antisymm
  have := IsLocalHom.of_surjective q su
  have fin := RingHom.Finite.of_surjective q su
  set k := q.comp (algebraMap R _)
  have oT : Th.IsPointOfSheet (ρ.map k) := on_map W.theory_upTo on ((on.1.iwasawa S.LevelClassGroup).map_finite fin)
  have oS : Th.IsPointOfSheet ((dn S ρ).map k) := on_map W.PS hρ.low ((hρ.low.1.iwasawa S.LevelClassGroup).map_finite fin)
  have lS := (Pt.centre_map_le _ k).trans le
  have lT := (Pt.centre_map_le _ k).trans le'
  have fT : (((x.germ T.LevelClassGroup).pull (T.divTw T _)).map q').fst = ρ.map k := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, Sheet.divTw_fst, e, hq]
    exact RingHom.ext fun μ => congrArg q ((push R _).commutes _)
  have fS : ((((dn S x).germ S.LevelClassGroup).pull (S.divTw S _)).map q).fst = (dn S ρ).map k := by rw [Pt.fst, Pt.map_pull, ← Pt.fst, Sheet.divTw_fst, e₀]; rfl
  rw [BoundedMeasures.L, BoundedMeasures.L, ← θ'.val_map _ _ _ (by rw [Sheet.divTw_fst, e]; exact BoundedMeasures.over_iwasawa (on.1.over le') _) (fT ▸ oT.1.over lT),
    ← θ.val_map _ _ _ (by rw [Sheet.divTw_fst, e₀]; exact BoundedMeasures.over_iwasawa (hρ.low.1.over le) _) (fS ▸ oS.1.over lS)]
  have d : S.DeepLE T := ⟨W.le, fun w a b => (deep w a).resolve_left fun h => b (S.isLevel.pPlaces_subset h)⟩
  refine .trans ?_ (euler_units hθ d (by rwa [fS]) (by rwa [fS]) fun w hw nw => (s w hw nw).imp fun φ h => ⟨h.1, ?_⟩)
  · refine W.two.katzUnique W.hS W.hT W.le le_rfl deep (fun _ a b => (b a).elim) hθ hθ' _ (by rwa [fT]) (by rwa [fT]) (fT ▸ unr_map hρ.unr k)
      ((Pt.augIdeal_le_ker _).2 fun c hc => Units.ext ?_) _ ?_ (by rwa [fst_pull, Pt.pull_id, fS]) (by rwa [fst_pull, Pt.pull_id, fS])
    · have a := snd_chr x q' c
      rw [show dl x (Fin.last _) (T.sec c) = 1 from (Pt.augIdeal_le_ker _).1 tor _ ((T.glob (Fin.last _)).toMonoidHom.isOfFinOrder hc),
        Units.val_one, map_one, map_one, one_mul] at a
      rw [a, hq]
      exact (congrArg q (push_of ..)).trans (qt _ ((lower W.le).toMonoidHom.isOfFinOrder hc))
    rw [hq, ← Pt.map_map, ← Pt.map_pull (x.germ T.LevelClassGroup), Pt.germ_push, dn, Pt.germ_pull]
    simp only [Pt.map_pull, Pt.pull_pull]
    refine congrArg (Pt.map · q) (Pt.pull_congr _ fun ⟨t, c⟩ => Units.ext ?_)
    show x.germ S.LevelClassGroup (of O (S.toTor T _ le_rfl (S.divTw S _ (t, lower W.le c)).1, lower W.le c)) =
      x.germ S.LevelClassGroup (of O ((T.divTw T _ (S.toTor T _ le_rfl t, c)).1, lower W.le c))
    have a := DFunLike.congr_fun (congrArg Pt.chr e₀) t
    have b : x.chr (T.glob (Fin.last _) c) = (dn S x).chr (S.glob (Fin.last _) (lower W.le c)) :=
      (dl_eq_dl_up_dn W.uS W.le un iu (T.sec c)).trans (by rw [delta_up, W.uT.artin_section]; rfl)
    simp only [← e, dn, Pt.chr_pull] at a b
    simp only [Pt.germ_of, Sheet.divTw_apply, map_mul, map_inv, a, b]
  have a := congrArg (residue C) (snd_chr (dn S x) q (S.toCl φ))
  have b : residue C (q (of R (S.toCl φ) - 1)) = 0 := (residue_eq_zero_iff _).2 (map_nonunit q _ fun h => by simpa using h.map (aug R S.LevelClassGroup))
  generalize (((((dn S x).germ S.LevelClassGroup).pull (S.divTw S _)).map q).snd.chr (S.toCl φ) : C) = t at a ⊢
  have m : (Th.hecke ((dn S ρ).map k) (F.prime w)).map (residue C) = ∏ i, (1 - Polynomial.C (residue C (dl (up W.le ((dn S ρ).map k)) i (T.loc w φ))) * Polynomial.X) :=
    hecke_mod W.PS W.le oS (maximalIdeal.isMaximal C).ne_top oS.1.2.eis_le hw nw h.1
  rw [fS, ← residue_ne_zero_iff_isUnit, ← Polynomial.eval_map_apply, m, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  refine fun i _ z => (((h.2 _ _ i.castSucc_lt_last.ne').map k).map (residue C)).ne_zero ?_
  have c : (dn S ρ).chr (S.glob i (S.toCl φ)) = dl (dn S x) i.castSucc (S.sec (S.toCl φ)) := by rw [← e₀, Pt.chr_pull, delta_apply₂, ← trunc_emb]; rfl
  rw [dl_up_loc_eq_chr_glob W.le hw φ h.1.mem_D, Pt.coe_chr_map, c] at z
  simp only [map_sub, map_mul, map_one, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, k,
    RingHom.comp_apply] at a b z ⊢
  linear_combination residue C (q (algebraMap R _ (dl (dn S x) (Fin.last _) (S.sec (S.toCl φ))))) * z +
    residue C (q (algebraMap R _ (dl (dn S x) i.castSucc (S.sec (S.toCl φ))))) * (a + b)

end ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
