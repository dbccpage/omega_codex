import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Descent
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {w : F.Prime}
  {O A B R R' : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing B] [CommRing R] [CommRing R']
  {ι : O →+* A} {f : A →+* R} {P : GPt F n A} {x x' : Pt O (S.Tor (n + 1)) R}

noncomputable def rt (x : Pt O (S.Tor (n + 1)) R) (w : F.Prime) (i : Fin (n + 1)) : R := x.chr (S.emb i (S.loc w.place (frob w)))

theorem torusCoordinate_map (g : R →+* R') (i) : rt (x.map g) w i = g (rt x w i) := rfl

theorem perm_loc (v : S.primes) (s : Equiv.Perm (Fin (n + 1))) (i g) :
    S.perm v s (S.emb i (S.loc w.place g)) = S.emb (if w = v then s i else i) (S.loc w.place g) := by
  refine funext fun l => S.ext_proj fun u => ?_
  change S.proj u (S.part {v}ᶜ (S.emb i _ l) * S.part {v} (S.emb i _ (s⁻¹ l))) = _
  simp only [map_mul, S.proj_part, Fld.Lev.Sd.emb_apply, apply_ite (S.proj u), map_one, Equiv.Perm.inv_eq_iff_eq]
  by_cases e : u.1 = w
  · subst e; by_cases e : u = v <;> simp [e]
  · simp [S.loc_place, S.proj_incl_of_ne e]

theorem exists_loc (a : w.H) : ∃ g ∈ Dec w, S.incl w a = S.loc w.place g := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
  exact ⟨⟨g, g.2.2⟩, g.2.1, by rw [S.loc_place, cl, dif_pos g.2]⟩

theorem chr_loc_eq_one (y : Pt O S.H R) (d : Deep w) (hτ : y.chr (S.loc w.place (tau w)) = 1)
    (hφ : y.chr (S.loc w.place (frob w)) = 1) {g} (hg : g ∈ Dec w) : y.chr (S.loc w.place g) = 1 := by
  have c : IsClosed (y.chr.ker : Set S.H) := by
    convert Fld.Lev.Sd.isClosed_ker (RingHom.ker y) using 2
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Fld.Lev.Sd.character_eq_one_iff_sub_one_mem, RingHom.sub_mem_ker_iff, map_one, Units.ext_iff]; rfl
  have c' : IsClosed ((y.chr.ker.comap (S.locHom w.place).toMonoidHom).map (Subgroup.subtype _) : Set (𝔾 p)) :=
    (w.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ (c.preimage (S.locHom w.place).continuous)
  obtain ⟨a, ha, e⟩ := d.marked.toIsOver.D_le (K := F.K) c' ⟨⟨_, tau_mem d.not_wild, (tau w).2⟩, hτ, rfl⟩
    ⟨⟨_, frob_mem w, (frob w).2⟩, hφ, rfl⟩ ⟨hg, g.2⟩
  exact (congrArg (fun a => y.chr (S.loc w.place a)) e).symm.trans ha

theorem isRoot_diag {t : Fin n → R} (y : Mat n R) (a : Fin (n + 1)) (h0 : ∀ j : Fin n, a ≤ j.succ → t j = 0) :
    (toMat t y).charpoly.IsRoot (y a a) := by
  let β (i : Fin (n + 1)) : ℕ := i + 1 - a
  have tr : (toMat t y).BlockTriangular β := fun i l lt => by
    simp only [β] at lt
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ ⟨i - 1, by omega⟩) ?_) _
    rw [if_pos (by simp only; omega), h0 _ (by simp [Fin.le_def]; omega)]
  let : Unique {i // β i = β a} := ⟨⟨a, rfl⟩, fun ⟨i, h⟩ => Subtype.ext (show i = a by simp only [β] at h; omega)⟩
  rw [tr.charpoly, IsRoot, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem β (Finset.mem_univ a)) ?_
  rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ (⟨a, rfl⟩ : {i // β i = β a})]
  simp [Matrix.toSquareBlock_def, toMat_apply]

variable (h : IsLocPt b S P)
include h

theorem roots (hx : P.ToTorus b S ι f x) (hw : w ∈ S.primes) (d : Deep w) :
    (P.mat (frob w)).charpoly.map f = ∏ i, (X - Polynomial.C (rt x w i)) := by
  rw [← Matrix.charpoly_map, ← GPt.mat_map]; exact (hx.chars h.p_mem).1.roots w hw d

theorem chr_loc_eq_of_rt_eq (hx : P.ToTorus b S ι f x) (hw : w ∈ S.primes) (d : Deep w) {i l} (e : rt x w i = rt x w l) {g}
    (hg : g ∈ Dec w) : x.chr (S.emb i (S.loc w.place g)) = x.chr (S.emb l (S.loc w.place g)) := by
  have iff (a) : (x.pull (S.emb i * (S.emb l)⁻¹)).chr a = 1 ↔ x.chr (S.emb i a) = x.chr (S.emb l a) := by
    rw [Pt.chr_pull, ← mul_inv_eq_one (b := x.chr _), ← map_inv, ← map_mul]; rfl
  refine (iff _).1 (chr_loc_eq_one _ d ((iff _).2 (Units.ext ?_)) ((iff _).2 (Units.ext e)) hg)
  unfold rt at e
  simp only [(hx.chars h.p_mem).1.chart w hw d, e]

theorem torus_perm (hx : P.ToTorus b S ι f x) {v : S.primes} (d : Deep v.1) (s) : P.ToTorus b S ι f (x.pull (S.perm v s)) := by
  obtain ⟨B, _, _, j, g, δ, fin, e, ch, sm, rfl⟩ := hx
  have hp : (p : B) ∈ maximalIdeal B := by
    simpa using (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fin.to_isIntegral (maximalIdeal B))).ge h.p_mem
  have key (w : F.Prime) (i g) : δ.comp (S.perm v s).toMonoidHom (S.emb i (S.loc w.place g)) = _ := congrArg δ (perm_loc v s i g)
  refine ⟨B, _, ‹_›, j, g, δ.comp (S.perm v s).toMonoidHom, fin, e, ⟨fun u hu g hg i => ?_, fun w hw dw => ?_, fun w hw dw i => ?_⟩,
    fun _ => sm _, by rw [Pt.map_pull, Pt.ofChr_pull _ _ ⟨_, inferInstance, hp, sm⟩]⟩
  · rw [key, if_neg fun e : u = v => d.not_wild (e ▸ hu), ch.wild u hu g hg]
  · simp only [key, ch.roots w hw dw]
    split_ifs
    exacts [(s.prod_comp _ _ (by simp)).symm, rfl]
  · rw [key, key, ch.chart w hw dw]

variable (hS : S.IsDeep)
include hS

theorem torus_ext (hx : P.ToTorus b S ι f x) (hx' : P.ToTorus b S ι f x')
    (e : ∀ w ∈ S.primes, Deep w → ∀ i, rt x w i = rt x' w i) : x = x' :=
  (h.existsUnique_torus hS ι f (rt x') (hx'.chars h.p_mem).1.roots).unique ⟨hx, e⟩ ⟨hx', fun _ _ _ _ => rfl⟩

theorem torus_lift {g : R →+* R'} {y} (hy : P.ToTorus b S ι (g.comp f) y) (r : F.Prime → Fin (n + 1) → R)
    (hr : ∀ w ∈ S.primes, Deep w → (P.mat (frob w)).charpoly.map f = ∏ i, (X - Polynomial.C (r w i)))
    (e : ∀ w ∈ S.primes, Deep w → ∀ i, g (r w i) = rt y w i) :
    ∃ x, P.ToTorus b S ι f x ∧ x.map g = y ∧ ∀ w ∈ S.primes, Deep w → ∀ i, rt x w i = r w i := by
  obtain ⟨x, ⟨hx, H⟩, -⟩ := h.existsUnique_torus hS ι f r (by simpa only [GPt.mat_map, Matrix.charpoly_map])
  exact ⟨x, hx, torus_ext h hS (hx.map g) hy fun w hw d i => (congrArg g (H w hw d i)).trans (e w hw d i), H⟩

theorem torus_inj {g : R →+* R'} (inj : Function.Injective g) {y} (hy : P.ToTorus b S ι (g.comp f) y)
    (e : ∀ w ∈ S.primes, Deep w → ∀ i, ∃ r, g r = rt y w i) : ∃ x, P.ToTorus b S ι f x ∧ x.map g = y := by
  choose! r e using e
  exact (torus_lift h hS hy r (fun w hw d => map_injective g inj (by
    simp [Polynomial.map_map, roots h hy hw d, Polynomial.map_prod, e w hw d])) e).imp fun _ H => ⟨H.1, H.2.1⟩

theorem torus_of_map {g : R →+* R'} (inj : Function.Injective g) (hy : P.ToTorus b S ι (g.comp f) (x.map g)) :
    P.ToTorus b S ι f x := by
  obtain ⟨x', a, e⟩ := torus_inj h hS inj hy fun w _ _ i => ⟨rt x w i, rfl⟩
  rwa [← (RingHom.cancel_left inj).1 e]

theorem stalk_inj [IsCNL R] [IsCNL R'] (hp : (p : R') ∈ maximalIdeal R') {c : R →+* R'} (inj : Function.Injective c)
    {δ : Pt O (S.Tor (n + 1)) B} (et : PEtale p δ) {k : B →+* R'} (hy : P.ToTorus b S ι (c.comp f) (δ.map k))
    (e : ∀ w ∈ S.primes, Deep w → ∀ i, ∃ r, c r = rt (δ.map k) w i) (m : ∀ b, ∃ w, k b - c w ∈ maximalIdeal R') :
    ∃ g : B →+* R, c.comp g = k := by
  obtain ⟨x, -, e⟩ := torus_inj h hS inj hy e
  exact (lift_through et c _ complete hp k x e m).imp fun _ => And.right

variable (ι) in
theorem exists_sum [Nontrivial R] (h0 : ∀ j, f (P.t j) = 0) :
    ∃ x, P.ToTorus b S ι f x ∧ ∀ i a g, S.art a = S.toCl g → x.chr (S.emb i a) = f (P.χ i g) := by
  obtain ⟨A', _, _, q, f, _, rfl, t0⟩ : ∃ (A' : Type) (_ : CommRing A') (_ : IsCNL A') (q : A →+* A') (f' : A' →+* R),
      IsLocalHom q ∧ f'.comp q = f ∧ (P.map q).t = 0 :=
    have := f.kerLift.domain_nontrivial
    ⟨A ⧸ RingHom.ker f, _, isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, _, f.kerLift,
      .of_surjective _ Ideal.Quotient.mk_surjective, rfl, funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (h0 j)⟩
  have h' := h.map q
  let χ (i) : F.G →* A'ˣ := MonoidHom.toHomUnits ⟨⟨(P.map q).χ i, by rw [GPt.χ, h'.one]; simp⟩, fun g g' => by
    simp only [GPt.χ]; rw [h'.mul, groupMul_y_eq_algebraMul, t0, triangularAlgebraMul_zero_diag]⟩
  obtain ⟨has, t, -⟩ := h'.toTorus_sum hS (q.comp ι) t0 χ fun _ _ => rfl
  refine ⟨_, (h.toTorus_comp hS q f).1 (t.map f), fun i a g e => ?_⟩
  rw [Pt.coe_chr_map, Pt.chr_ofChr _ ⟨maximalIdeal A', inferInstance, h'.p_mem, Fld.Lev.sum_sub_one_mem has fun i g => ?_⟩,
    Fld.Lev.sum_emb, e, S.desc_toCl (has i)]
  · rfl
  · have := h'.mem (.y g i i)
    rwa [show (b.o n A').coord (.y g i i) = 1 from Matrix.one_apply_eq i] at this

theorem chr_sum [Nontrivial R] (h0 : ∀ j, f (P.t j) = 0) (hx : P.ToTorus b S ι f x)
    (ho : ∀ w ∈ S.primes, Deep w → ∀ i, rt x w i = f (P.χ i (frob w))) (i) {a g} (e : S.art a = S.toCl g) :
    x.chr (S.emb i a) = f (P.χ i g) := by
  obtain ⟨x', hx', H⟩ := exists_sum ι h hS h0
  rw [torus_ext h hS hx hx' fun w hw d i => (ho w hw d i).trans (H _ _ _ (S.artin_loc (S.mem_primes.1 hw) _ (frob_mem w))).symm, H _ _ _ e]

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
